import Target

namespace GapCover

def Clash (x y : ℕ) : Prop :=
  2 ≤ max x y - min x y ∧ max x y - min x y ∣ max x y

instance (x y : ℕ) : Decidable (Clash x y) := inferInstanceAs
  (Decidable (2 ≤ max x y - min x y ∧ max x y - min x y ∣ max x y))

theorem clash_comm {x y : ℕ} : Clash x y ↔ Clash y x := by
  simp only [Clash, max_comm y x, min_comm y x]

theorem disjoint_of_clash {S : Finset ℕ} (safe : avoidsDividingGaps S)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) : ¬ Clash x y := by
  intro h
  rcases le_total x y with hxy | hyx
  · have h' : 2 ≤ y - x ∧ y - x ∣ y := by
      simpa only [Clash, max_eq_right hxy, min_eq_left hxy] using h
    exact safe x hx y hy h'.1 h'.2
  · have h' : 2 ≤ x - y ∧ x - y ∣ x := by
      simpa only [Clash, max_eq_left hyx, min_eq_right hyx] using h
    exact safe y hy x hx h'.1 h'.2

structure Slot where
  even : ℕ
  odd : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Ord, Repr

def binsAt (bins : List (List (List Slot))) (odd : ℕ) : List Slot :=
  let i := odd / 2
  (((bins[i / 100]?).getD [])[i % 100]?).getD []

def checkChain (bins : List (List (List Slot))) (x start : ℕ) : List Slot → Bool
  | [] => decide (start = 10001)
  | e :: tail =>
    decide (e.even = x ∧ e.lo = start ∧ start < e.hi ∧ e.hi ≤ 10001 ∧
      e.odd % 2 = 1 ∧ 1 ≤ e.odd ∧ e.odd ≤ start ∧ Clash x e.odd ∧ e ∈ binsAt bins e.odd) &&
      checkChain bins x e.hi tail

def checkRow (bins : List (List (List Slot))) (row : List Slot × ℕ) : Bool :=
  let x := 2 * (row.2 + 1)
  if row.1.isEmpty then decide (x = 2 ^ Nat.log 2 x) else checkChain bins x x row.1

def compatible (a b : Slot) : Prop :=
  a.hi ≤ b.lo ∨ b.hi ≤ a.lo ∨ a.even = b.even ∨ Clash a.even b.even

instance (a b : Slot) : Decidable (compatible a b) := inferInstanceAs
  (Decidable (a.hi ≤ b.lo ∨ b.hi ≤ a.lo ∨ a.even = b.even ∨ Clash a.even b.even))

def checkPairs : List Slot → Bool
  | [] => true
  | e :: tail => tail.all (fun other => decide (compatible e other)) && checkPairs tail

def rowBlocksOK (bins : List (List (List Slot))) (blocks : List (List (List Slot))) : ℕ → Bool
  | start =>
    match blocks with
    | [] => decide (start = 5000)
    | block :: tail =>
      (block.zipIdx start).all (checkRow bins) &&
        rowBlocksOK bins tail (start + block.length)

def binsOK (bins : List (List (List Slot))) : Bool := bins.all (fun block => block.all checkPairs)

theorem check_at_getD {α : Type} {l : List α} {f : α → Bool} {fallback : α}
    (h : l.all f = true) (d : f fallback = true) (i : ℕ) :
    f (l[i]?.getD fallback) = true := by
  cases e : l[i]? with
  | none => simpa [e] using d
  | some a =>
    have mem : a ∈ l := List.mem_of_getElem? e
    simpa [e] using List.all_eq_true.mp h a mem

theorem bin_checked {bins : List (List (List Slot))} (h : binsOK bins = true) (odd : ℕ) :
    checkPairs (binsAt bins odd) = true := by
  exact check_at_getD (check_at_getD h rfl _) rfl _

theorem chain_sound {bins : List (List (List Slot))} {x start n : ℕ} {slots : List Slot}
    (checked : checkChain bins x start slots = true) (startLe : start ≤ n) (nBound : n < 10001) :
    ∃ e, e.even = x ∧ e.lo ≤ n ∧ n < e.hi ∧ e.odd % 2 = 1 ∧
      1 ≤ e.odd ∧ e.odd ≤ n ∧ Clash x e.odd ∧ e ∈ binsAt bins e.odd := by
  induction slots generalizing start with
  | nil =>
      simp [checkChain] at checked
      omega
  | cons e tail ih =>
      simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨value, lower, _, _, odd, positive, oddLe, conflict, mem⟩, rest⟩ := checked
      by_cases before : n < e.hi
      · exact ⟨e, value, by omega, before, odd, positive, oddLe.trans startLe, conflict, mem⟩
      · exact ih rest (by omega)

theorem rowBlocks_sound {bins rows : List (List (List Slot))} {start : ℕ}
    (checked : rowBlocksOK bins rows start = true) :
    start + rows.flatten.length = 5000 ∧
      (rows.flatten.zipIdx start).all (checkRow bins) = true := by
  induction rows generalizing start with
  | nil =>
    simp [rowBlocksOK] at checked
    exact ⟨by simpa using checked, rfl⟩
  | cons block tail ih =>
    simp only [rowBlocksOK, Bool.and_eq_true] at checked
    have rest := ih checked.2
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc, List.zipIdx_append,
      List.all_append, checked.1, rest.2]
    exact ⟨rest.1, rfl⟩

theorem rows_sound {bins rows : List (List (List Slot))} (checked : rowBlocksOK bins rows 0 = true)
    {x n : ℕ} (even : x % 2 = 0) (positive : 1 ≤ x) (xLe : x ≤ n) (nBound : n ≤ 10000)
    (nonpower : x ≠ 2 ^ Nat.log 2 x) :
    ∃ e, e.even = x ∧ e.lo ≤ n ∧ n < e.hi ∧ e.odd % 2 = 1 ∧
      1 ≤ e.odd ∧ e.odd ≤ n ∧ Clash x e.odd ∧ e ∈ binsAt bins e.odd := by
  obtain ⟨length, valid⟩ := rowBlocks_sound checked
  simp only [Nat.zero_add] at length
  let i := x / 2 - 1
  have equation : 2 * (i + 1) = x := by dsimp [i]; omega
  have inBounds : i < rows.flatten.length := by rw [length]; dsimp [i]; omega
  let row := rows.flatten[i]
  have mem : (row, i) ∈ rows.flatten.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem inBounds
  have ok := List.all_eq_true.mp valid (row, i) mem
  have chain : checkChain bins x x row = true := by
    cases h : row
    · simp [checkRow, equation, h, nonpower] at ok
    · simpa [checkRow, equation, h] using ok
  exact chain_sound chain xLe (by omega)
theorem compatible_comm {a b : Slot} : compatible a b ↔ compatible b a := by
  unfold compatible
  rw [clash_comm (x := a.even) (y := b.even), eq_comm (a := a.even)]
  exact ⟨fun h => h.elim (fun a => Or.inr (Or.inl a)) (fun a => a.elim Or.inl (fun a => Or.inr (Or.inr a))),
    fun h => h.elim (fun a => Or.inr (Or.inl a)) (fun a => a.elim Or.inl (fun a => Or.inr (Or.inr a)))⟩

theorem pairs_sound {slots : List Slot} (checked : checkPairs slots = true)
    {a b : Slot} (am : a ∈ slots) (bm : b ∈ slots) (diff : a.even ≠ b.even) :
    compatible a b := by
  induction slots with
  | nil => simp at am
  | cons e tail ih =>
      simp only [checkPairs, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp am with rfl | atail
      · rcases List.mem_cons.mp bm with rfl | btail
        · exact (diff rfl).elim
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp checked.1 b btail)
      · rcases List.mem_cons.mp bm with rfl | btail
        · exact compatible_comm.mp (decide_eq_true_eq.mp (List.all_eq_true.mp checked.1 a atail))
        · exact ih checked.2 atail btail

theorem compatible_overlap {a b : Slot} {n : ℕ} (ok : compatible a b)
    (aLo : a.lo ≤ n) (aHi : n < a.hi) (bLo : b.lo ≤ n) (bHi : n < b.hi)
    (diff : a.even ≠ b.even) : Clash a.even b.even := by
  rcases ok with bad | bad | bad | yes
  · omega
  · omega
  · exact (diff bad).elim
  · exact yes

end GapCover
