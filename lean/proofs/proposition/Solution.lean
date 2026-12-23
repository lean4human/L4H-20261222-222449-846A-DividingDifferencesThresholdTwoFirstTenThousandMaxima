import Target
import GapCertificate.CoverCounting
import GapCertificate.LowerWitness
import GapCertificate.CertificateChecks

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n positive nBound
  unfold gapMaximumTwo
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro S member
    obtain ⟨inside, safe⟩ := Finset.mem_filter.mp member
    exact GapCover.bound_of_cover GapCover.certificate_rows GapCover.certificate_bins
      nBound (Finset.mem_powerset.mp inside) safe
  · obtain ⟨S, inside, safe, card⟩ := GapCover.lower_witness positive
    rw [← card]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inside, safe⟩)
