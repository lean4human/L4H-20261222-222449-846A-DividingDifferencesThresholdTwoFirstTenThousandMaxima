import Mathlib.Data.Nat.Prime.Basic
import GapCertificate.CoverCore

namespace GapCover

private theorem even_two_pow {k : ℕ} (positive : 0 < k) : 2 ∣ (2 : ℕ) ^ k :=
  dvd_pow_self 2 (Nat.ne_of_gt positive)

private theorem odd_not_dvd_two_pow {d k : ℕ} (large : 2 ≤ d) (odd : d % 2 = 1) :
    ¬ d ∣ (2 : ℕ) ^ k := by
  intro divides
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divides
  cases j with
  | zero => simp at large
  | succ j =>
    have residue := Nat.dvd_iff_mod_eq_zero.mp (even_two_pow (Nat.succ_pos j))
    omega

private theorem odds_safe {x y : ℕ} (oddX : x % 2 = 1) (oddY : y % 2 = 1)
    (gap : 2 ≤ y - x) : ¬ y - x ∣ y := by
  intro divides
  have evenGap : 2 ∣ y - x := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have evenY := Nat.dvd_iff_mod_eq_zero.mp (evenGap.trans divides)
  omega

private theorem odd_and_power_safe {x k : ℕ} (oddX : x % 2 = 1)
    (positive : 0 < k) : ¬ Clash x (2 ^ k) := by
  have evenY := Nat.dvd_iff_mod_eq_zero.mp (even_two_pow positive)
  intro clash
  rcases le_total x (2 ^ k) with order | order
  · rw [Clash, max_eq_right order, min_eq_left order] at clash
    exact odd_not_dvd_two_pow clash.1 (by omega) clash.2
  · rw [Clash, max_eq_left order, min_eq_right order] at clash
    have divides : x - 2 ^ k ∣ (2 : ℕ) ^ k := by
      have subtract := Nat.dvd_sub clash.2 (dvd_refl (x - 2 ^ k))
      rwa [Nat.sub_sub_self order] at subtract
    exact odd_not_dvd_two_pow clash.1 (by omega) divides

private theorem powers_safe {i j : ℕ} (gap : 2 ≤ 2 ^ (2 * j + 1) - 2 ^ (2 * i + 1)) :
    ¬ (2 ^ (2 * j + 1) - 2 ^ (2 * i + 1)) ∣ (2 : ℕ) ^ (2 * j + 1) := by
  intro divides
  have order : i < j := by
    have lt : (2 : ℕ) ^ (2 * i + 1) < 2 ^ (2 * j + 1) := by omega
    have exponentOrder := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp lt
    omega
  let k := 2 * (j - i)
  have kLarge : 2 ≤ k := by dsimp [k]; omega
  have exponents : 2 * j + 1 = 2 * i + 1 + k := by dsimp [k]; omega
  have factor : (2 : ℕ) ^ (2 * j + 1) - 2 ^ (2 * i + 1) =
      2 ^ (2 * i + 1) * (2 ^ k - 1) := by
    conv_lhs => rw [exponents, pow_add]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have dLarge : 2 ≤ (2 : ℕ) ^ k - 1 := by
    have four : (2 : ℕ) ^ 2 ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) kLarge
    omega
  have even := Nat.dvd_iff_mod_eq_zero.mp (even_two_pow (by omega : 0 < k))
  rw [factor] at divides
  apply odd_not_dvd_two_pow dLarge (by omega : (2 ^ k - 1) % 2 = 1)
  exact (dvd_mul_left (2 ^ k - 1) (2 ^ (2 * i + 1))).trans divides

private def oddLabels (n : ℕ) : Finset ℕ :=
  (Finset.range ((n + 1) / 2)).image (fun i => 2 * i + 1)

private def powerLabels (n : ℕ) : Finset ℕ :=
  (Finset.range ((Nat.log 2 n + 1) / 2)).image (fun i => 2 ^ (2 * i + 1))

private theorem oddLabels_odd {n x : ℕ} (mem : x ∈ oddLabels n) : x % 2 = 1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
  omega

private theorem powerLabels_even {n x : ℕ} (mem : x ∈ powerLabels n) : x % 2 = 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
  exact Nat.dvd_iff_mod_eq_zero.mp (even_two_pow (by omega))

theorem lower_witness {n : ℕ} (positive : 1 ≤ n) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ avoidsDividingGaps S ∧
      S.card = (n + 1) / 2 + (Nat.log 2 n + 1) / 2 := by
  refine ⟨oddLabels n ∪ powerLabels n, ?_, ?_, ?_⟩
  · intro x mem
    rcases Finset.mem_union.mp mem with odd | power
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp odd
      have bound := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp power
      have bound := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨Nat.pow_pos (by decide),
        (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mp (by omega)⟩
  · intro x mx y my gap
    have lt : x < y := by omega
    have conflict (d : y - x ∣ y) : Clash x y := by
      simpa only [Clash, max_eq_right lt.le, min_eq_left lt.le] using And.intro gap d
    rcases Finset.mem_union.mp mx with ox | px <;> rcases Finset.mem_union.mp my with oy | py
    · exact odds_safe (oddLabels_odd ox) (oddLabels_odd oy) gap
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp py
      exact fun d => odd_and_power_safe (oddLabels_odd ox) (by omega) (conflict d)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp px
      exact fun d => odd_and_power_safe (oddLabels_odd oy) (by omega) (clash_comm.mp (conflict d))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp px
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp py
      exact powers_safe gap
  · have disjoint : Disjoint (oddLabels n) (powerLabels n) := by
      refine Finset.disjoint_left.mpr ?_
      intro x ox px
      have odd := oddLabels_odd ox
      have even := powerLabels_even px
      omega
    have injectiveOdd : Function.Injective (fun i : ℕ => 2 * i + 1) := by
      intro i j eq
      change 2 * i + 1 = 2 * j + 1 at eq
      omega
    have injectivePower : Function.Injective (fun i : ℕ => (2 : ℕ) ^ (2 * i + 1)) := by
      intro i j eq
      have same := congrArg (Nat.log 2) eq
      simp only [Nat.log_pow Nat.one_lt_two] at same
      omega
    rw [Finset.card_union_of_disjoint disjoint, oddLabels, powerLabels,
      Finset.card_image_of_injective _ injectiveOdd,
      Finset.card_image_of_injective _ injectivePower, Finset.card_range, Finset.card_range]

end GapCover
