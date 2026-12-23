import Mathlib.Data.Finset.Card
import GapCertificate.CoverCore

namespace GapCover

def freePower (x : ℕ) : Prop := x % 2 = 0 ∧ x = 2 ^ Nat.log 2 x

instance (x : ℕ) : Decidable (freePower x) :=
  inferInstanceAs (Decidable (x % 2 = 0 ∧ x = 2 ^ Nat.log 2 x))

private theorem powers_bound {n : ℕ} {S : Finset ℕ}
    (inside : S ⊆ Finset.Icc 1 n) (safe : avoidsDividingGaps S) :
    (S.filter freePower).card ≤ (Nat.log 2 n + 1) / 2 := by
  let index := fun x : ℕ => (Nat.log 2 x + 1) / 2
  have imageBound : Set.MapsTo index (S.filter freePower)
      (Finset.Icc 1 ((Nat.log 2 n + 1) / 2) : Finset ℕ) := by
    intro x hx
    obtain ⟨member, even, _⟩ := Finset.mem_filter.mp hx
    have bounds := Finset.mem_Icc.mp (inside member)
    have two : 2 ≤ x := by omega
    have logLow : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by simpa using two)
    have logHigh := Nat.log_mono_right (b := 2) bounds.2
    exact Finset.mem_Icc.mpr ⟨by dsimp [index]; omega, by dsimp [index]; omega⟩
  have injective : (S.filter freePower : Set ℕ).InjOn index := by
    intro x hx y hy eq
    obtain ⟨mx, xe, xp⟩ := Finset.mem_filter.mp hx
    obtain ⟨my, ye, yp⟩ := Finset.mem_filter.mp hy
    have bx := Finset.mem_Icc.mp (inside mx)
    have by' := Finset.mem_Icc.mp (inside my)
    by_contra different
    rcases lt_or_gt_of_ne different with h | h
    · have exponents : Nat.log 2 y = Nat.log 2 x + 1 := by
        have mono := Nat.log_mono_right (b := 2) h.le
        have strict : Nat.log 2 x ≠ Nat.log 2 y := fun same => h.ne (xp.trans ((congrArg (2 ^ ·) same).trans yp.symm))
        dsimp [index] at eq
        omega
      have y2 : y = 2 * x := by rw [yp, exponents, pow_succ, ← xp, Nat.mul_comm]
      have gap : y - x = x := by omega
      have divides : y - x ∣ y := by rw [gap, y2]; exact dvd_mul_left x 2
      exact safe x mx y my (by omega) divides
    · have exponents : Nat.log 2 x = Nat.log 2 y + 1 := by
        have mono := Nat.log_mono_right (b := 2) h.le
        have strict : Nat.log 2 y ≠ Nat.log 2 x := fun same => h.ne (yp.trans ((congrArg (2 ^ ·) same).trans xp.symm))
        dsimp [index] at eq
        omega
      have x2 : x = 2 * y := by rw [xp, exponents, pow_succ, ← yp, Nat.mul_comm]
      have gap : x - y = y := by omega
      have divides : x - y ∣ x := by rw [gap, x2]; exact dvd_mul_left y 2
      exact safe y my x mx (by omega) divides
  have bound := Finset.card_le_card_of_injOn index imageBound injective
  simpa using bound

theorem bound_of_cover {rows bins : List (List (List Slot))}
    (rcheck : rowBlocksOK bins rows 0 = true) (bcheck : binsOK bins = true)
    {n : ℕ} (nBound : n ≤ 10000)
    {S : Finset ℕ} (inside : S ⊆ Finset.Icc 1 n) (safe : avoidsDividingGaps S) :
    S.card ≤ (n + 1) / 2 + (Nat.log 2 n + 1) / 2 := by
  classical
  let others := S.filter fun x => ¬ freePower x
  let Pick (x o : ℕ) : Prop :=
    o % 2 = 1 ∧ 1 ≤ o ∧ o ≤ n ∧
      (x = o ∨ ∃ e ∈ binsAt bins e.odd, e.even = x ∧ e.odd = o ∧ e.lo ≤ n ∧ n < e.hi ∧ Clash x o)
  have existsLabel (x : ℕ) (hx : x ∈ others) : ∃ o, Pick x o := by
    have filtered := Finset.mem_filter.mp hx
    obtain ⟨positive, xLe⟩ := Finset.mem_Icc.mp (inside filtered.1)
    by_cases even : x % 2 = 0
    · obtain ⟨e, ee, lo, hi, odd, op, upper, conflict, em⟩ :=
        rows_sound rcheck even positive xLe nBound fun power => filtered.2 ⟨even, power⟩
      exact ⟨e.odd, odd, op, upper, Or.inr ⟨e, em, ee, rfl, lo, hi, conflict⟩⟩
    · exact ⟨x, by omega, positive, xLe, Or.inl rfl⟩
  let label := fun x => if mem : x ∈ others then Classical.choose (existsLabel x mem) else 0
  have spec (x) (mem : x ∈ others) : Pick x (label x) := by
    simpa [label, mem] using Classical.choose_spec (existsLabel x mem)
  let index := fun x => (label x + 1) / 2
  have bound : Set.MapsTo index others (Finset.Icc 1 ((n + 1) / 2) : Finset ℕ) := by
    intro x hx
    obtain ⟨odd, pos, upper, _⟩ := spec x hx
    exact Finset.mem_Icc.mpr ⟨by dsimp [index]; omega, by dsimp [index]; omega⟩
  have injective : (others : Set ℕ).InjOn index := by
    intro x hx y hy sameIndex
    obtain ⟨ox, _, _, caseX⟩ := spec x hx
    obtain ⟨oy, _, _, caseY⟩ := spec y hy
    have sameLabel : label x = label y := by dsimp [index] at sameIndex; omega
    have sx := (Finset.mem_filter.mp hx).1
    have sy := (Finset.mem_filter.mp hy).1
    rcases caseX with xSelf | ⟨a, am, ax, ao, al, ah, ac⟩
    · rcases caseY with ySelf | ⟨b, bm, by', bo, bl, bh, bc⟩
      · exact xSelf.trans (sameLabel.trans ySelf.symm)
      · have : x = label y := xSelf.trans sameLabel
        exact False.elim (disjoint_of_clash safe sy sx (this ▸ bc))
    · rcases caseY with ySelf | ⟨b, bm, by', bo, bl, bh, bc⟩
      · have : y = label x := ySelf.trans sameLabel.symm
        exact False.elim (disjoint_of_clash safe sx sy (this ▸ ac))
      · by_contra h
        have diff : a.even ≠ b.even := fun eq => h (ax.symm.trans (eq.trans by'))
        have labels : a.odd = b.odd := ao.trans (sameLabel.trans bo.symm)
        have common : b ∈ binsAt bins a.odd := labels.symm ▸ bm
        have conflict := compatible_overlap
          (pairs_sound (bin_checked bcheck a.odd) am common diff) al ah bl bh diff
        exact disjoint_of_clash safe sx sy (ax ▸ by' ▸ conflict)
  have otherLe := Finset.card_le_card_of_injOn index bound injective
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at otherLe
  rw [← Finset.card_filter_add_card_filter_not (s := S) freePower]
  exact (Nat.add_le_add (powers_bound inside safe) otherLe).trans_eq (Nat.add_comm _ _)

end GapCover
