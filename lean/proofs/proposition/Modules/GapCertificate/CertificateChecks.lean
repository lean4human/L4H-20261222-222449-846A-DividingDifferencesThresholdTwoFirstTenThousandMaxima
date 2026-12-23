import GapCertificate.CertificateRows
import GapCertificate.CertificateBins

namespace GapCover

private theorem rows_cons {bins : List (List (List Slot))} {block : List (List Slot)}
    {rest : List (List (List Slot))} {start next : ℕ}
    (length : start + block.length = next) (checked : (block.zipIdx start).all (checkRow bins) = true)
    (tail : rowBlocksOK bins rest next = true) : rowBlocksOK bins (block :: rest) start = true := by
  simp only [rowBlocksOK, Bool.and_eq_true, length]
  exact ⟨checked, tail⟩

private theorem bins_cons {block : List (List Slot)} {rest : List (List (List Slot))}
    (checked : block.all checkPairs = true) (tail : binsOK rest = true) :
    binsOK (block :: rest) = true := by
  simpa only [binsOK, List.all_cons, Bool.and_eq_true] using And.intro checked tail

private theorem rows0 : (certRowsBlock0.zipIdx 0).all (checkRow certBins) = true := by decide +kernel
private theorem bins0 : certBinsBlock0.all checkPairs = true := by decide +kernel

private theorem rows1 : (certRowsBlock1.zipIdx 100).all (checkRow certBins) = true := by decide +kernel
private theorem bins1 : certBinsBlock1.all checkPairs = true := by decide +kernel

private theorem rows2 : (certRowsBlock2.zipIdx 200).all (checkRow certBins) = true := by decide +kernel
private theorem bins2 : certBinsBlock2.all checkPairs = true := by decide +kernel

private theorem rows3 : (certRowsBlock3.zipIdx 300).all (checkRow certBins) = true := by decide +kernel
private theorem bins3 : certBinsBlock3.all checkPairs = true := by decide +kernel

private theorem rows4 : (certRowsBlock4.zipIdx 400).all (checkRow certBins) = true := by decide +kernel
private theorem bins4 : certBinsBlock4.all checkPairs = true := by decide +kernel

private theorem rows5 : (certRowsBlock5.zipIdx 500).all (checkRow certBins) = true := by decide +kernel
private theorem bins5 : certBinsBlock5.all checkPairs = true := by decide +kernel

private theorem rows6 : (certRowsBlock6.zipIdx 600).all (checkRow certBins) = true := by decide +kernel
private theorem bins6 : certBinsBlock6.all checkPairs = true := by decide +kernel

private theorem rows7 : (certRowsBlock7.zipIdx 700).all (checkRow certBins) = true := by decide +kernel
private theorem bins7 : certBinsBlock7.all checkPairs = true := by decide +kernel

private theorem rows8 : (certRowsBlock8.zipIdx 800).all (checkRow certBins) = true := by decide +kernel
private theorem bins8 : certBinsBlock8.all checkPairs = true := by decide +kernel

private theorem rows9 : (certRowsBlock9.zipIdx 900).all (checkRow certBins) = true := by decide +kernel
private theorem bins9 : certBinsBlock9.all checkPairs = true := by decide +kernel

private theorem rows10 : (certRowsBlock10.zipIdx 1000).all (checkRow certBins) = true := by decide +kernel
private theorem bins10 : certBinsBlock10.all checkPairs = true := by decide +kernel

private theorem rows11 : (certRowsBlock11.zipIdx 1100).all (checkRow certBins) = true := by decide +kernel
private theorem bins11 : certBinsBlock11.all checkPairs = true := by decide +kernel

private theorem rows12 : (certRowsBlock12.zipIdx 1200).all (checkRow certBins) = true := by decide +kernel
private theorem bins12 : certBinsBlock12.all checkPairs = true := by decide +kernel

private theorem rows13 : (certRowsBlock13.zipIdx 1300).all (checkRow certBins) = true := by decide +kernel
private theorem bins13 : certBinsBlock13.all checkPairs = true := by decide +kernel

private theorem rows14 : (certRowsBlock14.zipIdx 1400).all (checkRow certBins) = true := by decide +kernel
private theorem bins14 : certBinsBlock14.all checkPairs = true := by decide +kernel

private theorem rows15 : (certRowsBlock15.zipIdx 1500).all (checkRow certBins) = true := by decide +kernel
private theorem bins15 : certBinsBlock15.all checkPairs = true := by decide +kernel

private theorem rows16 : (certRowsBlock16.zipIdx 1600).all (checkRow certBins) = true := by decide +kernel
private theorem bins16 : certBinsBlock16.all checkPairs = true := by decide +kernel

private theorem rows17 : (certRowsBlock17.zipIdx 1700).all (checkRow certBins) = true := by decide +kernel
private theorem bins17 : certBinsBlock17.all checkPairs = true := by decide +kernel

private theorem rows18 : (certRowsBlock18.zipIdx 1800).all (checkRow certBins) = true := by decide +kernel
private theorem bins18 : certBinsBlock18.all checkPairs = true := by decide +kernel

private theorem rows19 : (certRowsBlock19.zipIdx 1900).all (checkRow certBins) = true := by decide +kernel
private theorem bins19 : certBinsBlock19.all checkPairs = true := by decide +kernel

private theorem rows20 : (certRowsBlock20.zipIdx 2000).all (checkRow certBins) = true := by decide +kernel
private theorem bins20 : certBinsBlock20.all checkPairs = true := by decide +kernel

private theorem rows21 : (certRowsBlock21.zipIdx 2100).all (checkRow certBins) = true := by decide +kernel
private theorem bins21 : certBinsBlock21.all checkPairs = true := by decide +kernel

private theorem rows22 : (certRowsBlock22.zipIdx 2200).all (checkRow certBins) = true := by decide +kernel
private theorem bins22 : certBinsBlock22.all checkPairs = true := by decide +kernel

private theorem rows23 : (certRowsBlock23.zipIdx 2300).all (checkRow certBins) = true := by decide +kernel
private theorem bins23 : certBinsBlock23.all checkPairs = true := by decide +kernel

private theorem rows24 : (certRowsBlock24.zipIdx 2400).all (checkRow certBins) = true := by decide +kernel
private theorem bins24 : certBinsBlock24.all checkPairs = true := by decide +kernel

private theorem rows25 : (certRowsBlock25.zipIdx 2500).all (checkRow certBins) = true := by decide +kernel
private theorem bins25 : certBinsBlock25.all checkPairs = true := by decide +kernel

private theorem rows26 : (certRowsBlock26.zipIdx 2600).all (checkRow certBins) = true := by decide +kernel
private theorem bins26 : certBinsBlock26.all checkPairs = true := by decide +kernel

private theorem rows27 : (certRowsBlock27.zipIdx 2700).all (checkRow certBins) = true := by decide +kernel
private theorem bins27 : certBinsBlock27.all checkPairs = true := by decide +kernel

private theorem rows28 : (certRowsBlock28.zipIdx 2800).all (checkRow certBins) = true := by decide +kernel
private theorem bins28 : certBinsBlock28.all checkPairs = true := by decide +kernel

private theorem rows29 : (certRowsBlock29.zipIdx 2900).all (checkRow certBins) = true := by decide +kernel
private theorem bins29 : certBinsBlock29.all checkPairs = true := by decide +kernel

private theorem rows30 : (certRowsBlock30.zipIdx 3000).all (checkRow certBins) = true := by decide +kernel
private theorem bins30 : certBinsBlock30.all checkPairs = true := by decide +kernel

private theorem rows31 : (certRowsBlock31.zipIdx 3100).all (checkRow certBins) = true := by decide +kernel
private theorem bins31 : certBinsBlock31.all checkPairs = true := by decide +kernel

private theorem rows32 : (certRowsBlock32.zipIdx 3200).all (checkRow certBins) = true := by decide +kernel
private theorem bins32 : certBinsBlock32.all checkPairs = true := by decide +kernel

private theorem rows33 : (certRowsBlock33.zipIdx 3300).all (checkRow certBins) = true := by decide +kernel
private theorem bins33 : certBinsBlock33.all checkPairs = true := by decide +kernel

private theorem rows34 : (certRowsBlock34.zipIdx 3400).all (checkRow certBins) = true := by decide +kernel
private theorem bins34 : certBinsBlock34.all checkPairs = true := by decide +kernel

private theorem rows35 : (certRowsBlock35.zipIdx 3500).all (checkRow certBins) = true := by decide +kernel
private theorem bins35 : certBinsBlock35.all checkPairs = true := by decide +kernel

private theorem rows36 : (certRowsBlock36.zipIdx 3600).all (checkRow certBins) = true := by decide +kernel
private theorem bins36 : certBinsBlock36.all checkPairs = true := by decide +kernel

private theorem rows37 : (certRowsBlock37.zipIdx 3700).all (checkRow certBins) = true := by decide +kernel
private theorem bins37 : certBinsBlock37.all checkPairs = true := by decide +kernel

private theorem rows38 : (certRowsBlock38.zipIdx 3800).all (checkRow certBins) = true := by decide +kernel
private theorem bins38 : certBinsBlock38.all checkPairs = true := by decide +kernel

private theorem rows39 : (certRowsBlock39.zipIdx 3900).all (checkRow certBins) = true := by decide +kernel
private theorem bins39 : certBinsBlock39.all checkPairs = true := by decide +kernel

private theorem rows40 : (certRowsBlock40.zipIdx 4000).all (checkRow certBins) = true := by decide +kernel
private theorem bins40 : certBinsBlock40.all checkPairs = true := by decide +kernel

private theorem rows41 : (certRowsBlock41.zipIdx 4100).all (checkRow certBins) = true := by decide +kernel
private theorem bins41 : certBinsBlock41.all checkPairs = true := by decide +kernel

private theorem rows42 : (certRowsBlock42.zipIdx 4200).all (checkRow certBins) = true := by decide +kernel
private theorem bins42 : certBinsBlock42.all checkPairs = true := by decide +kernel

private theorem rows43 : (certRowsBlock43.zipIdx 4300).all (checkRow certBins) = true := by decide +kernel
private theorem bins43 : certBinsBlock43.all checkPairs = true := by decide +kernel

private theorem rows44 : (certRowsBlock44.zipIdx 4400).all (checkRow certBins) = true := by decide +kernel
private theorem bins44 : certBinsBlock44.all checkPairs = true := by decide +kernel

private theorem rows45 : (certRowsBlock45.zipIdx 4500).all (checkRow certBins) = true := by decide +kernel
private theorem bins45 : certBinsBlock45.all checkPairs = true := by decide +kernel

private theorem rows46 : (certRowsBlock46.zipIdx 4600).all (checkRow certBins) = true := by decide +kernel
private theorem bins46 : certBinsBlock46.all checkPairs = true := by decide +kernel

private theorem rows47 : (certRowsBlock47.zipIdx 4700).all (checkRow certBins) = true := by decide +kernel
private theorem bins47 : certBinsBlock47.all checkPairs = true := by decide +kernel

private theorem rows48 : (certRowsBlock48.zipIdx 4800).all (checkRow certBins) = true := by decide +kernel
private theorem bins48 : certBinsBlock48.all checkPairs = true := by decide +kernel

private theorem rows49 : (certRowsBlock49.zipIdx 4900).all (checkRow certBins) = true := by decide +kernel
private theorem bins49 : certBinsBlock49.all checkPairs = true := by decide +kernel

theorem certificate_rows : rowBlocksOK certBins certRows 0 = true := by
  refine rows_cons (next := 100) rfl rows0 ?_
  refine rows_cons (next := 200) rfl rows1 ?_
  refine rows_cons (next := 300) rfl rows2 ?_
  refine rows_cons (next := 400) rfl rows3 ?_
  refine rows_cons (next := 500) rfl rows4 ?_
  refine rows_cons (next := 600) rfl rows5 ?_
  refine rows_cons (next := 700) rfl rows6 ?_
  refine rows_cons (next := 800) rfl rows7 ?_
  refine rows_cons (next := 900) rfl rows8 ?_
  refine rows_cons (next := 1000) rfl rows9 ?_
  refine rows_cons (next := 1100) rfl rows10 ?_
  refine rows_cons (next := 1200) rfl rows11 ?_
  refine rows_cons (next := 1300) rfl rows12 ?_
  refine rows_cons (next := 1400) rfl rows13 ?_
  refine rows_cons (next := 1500) rfl rows14 ?_
  refine rows_cons (next := 1600) rfl rows15 ?_
  refine rows_cons (next := 1700) rfl rows16 ?_
  refine rows_cons (next := 1800) rfl rows17 ?_
  refine rows_cons (next := 1900) rfl rows18 ?_
  refine rows_cons (next := 2000) rfl rows19 ?_
  refine rows_cons (next := 2100) rfl rows20 ?_
  refine rows_cons (next := 2200) rfl rows21 ?_
  refine rows_cons (next := 2300) rfl rows22 ?_
  refine rows_cons (next := 2400) rfl rows23 ?_
  refine rows_cons (next := 2500) rfl rows24 ?_
  refine rows_cons (next := 2600) rfl rows25 ?_
  refine rows_cons (next := 2700) rfl rows26 ?_
  refine rows_cons (next := 2800) rfl rows27 ?_
  refine rows_cons (next := 2900) rfl rows28 ?_
  refine rows_cons (next := 3000) rfl rows29 ?_
  refine rows_cons (next := 3100) rfl rows30 ?_
  refine rows_cons (next := 3200) rfl rows31 ?_
  refine rows_cons (next := 3300) rfl rows32 ?_
  refine rows_cons (next := 3400) rfl rows33 ?_
  refine rows_cons (next := 3500) rfl rows34 ?_
  refine rows_cons (next := 3600) rfl rows35 ?_
  refine rows_cons (next := 3700) rfl rows36 ?_
  refine rows_cons (next := 3800) rfl rows37 ?_
  refine rows_cons (next := 3900) rfl rows38 ?_
  refine rows_cons (next := 4000) rfl rows39 ?_
  refine rows_cons (next := 4100) rfl rows40 ?_
  refine rows_cons (next := 4200) rfl rows41 ?_
  refine rows_cons (next := 4300) rfl rows42 ?_
  refine rows_cons (next := 4400) rfl rows43 ?_
  refine rows_cons (next := 4500) rfl rows44 ?_
  refine rows_cons (next := 4600) rfl rows45 ?_
  refine rows_cons (next := 4700) rfl rows46 ?_
  refine rows_cons (next := 4800) rfl rows47 ?_
  refine rows_cons (next := 4900) rfl rows48 ?_
  refine rows_cons (next := 5000) rfl rows49 ?_
  rfl

theorem certificate_bins : binsOK certBins = true := by
  refine bins_cons bins0 ?_
  refine bins_cons bins1 ?_
  refine bins_cons bins2 ?_
  refine bins_cons bins3 ?_
  refine bins_cons bins4 ?_
  refine bins_cons bins5 ?_
  refine bins_cons bins6 ?_
  refine bins_cons bins7 ?_
  refine bins_cons bins8 ?_
  refine bins_cons bins9 ?_
  refine bins_cons bins10 ?_
  refine bins_cons bins11 ?_
  refine bins_cons bins12 ?_
  refine bins_cons bins13 ?_
  refine bins_cons bins14 ?_
  refine bins_cons bins15 ?_
  refine bins_cons bins16 ?_
  refine bins_cons bins17 ?_
  refine bins_cons bins18 ?_
  refine bins_cons bins19 ?_
  refine bins_cons bins20 ?_
  refine bins_cons bins21 ?_
  refine bins_cons bins22 ?_
  refine bins_cons bins23 ?_
  refine bins_cons bins24 ?_
  refine bins_cons bins25 ?_
  refine bins_cons bins26 ?_
  refine bins_cons bins27 ?_
  refine bins_cons bins28 ?_
  refine bins_cons bins29 ?_
  refine bins_cons bins30 ?_
  refine bins_cons bins31 ?_
  refine bins_cons bins32 ?_
  refine bins_cons bins33 ?_
  refine bins_cons bins34 ?_
  refine bins_cons bins35 ?_
  refine bins_cons bins36 ?_
  refine bins_cons bins37 ?_
  refine bins_cons bins38 ?_
  refine bins_cons bins39 ?_
  refine bins_cons bins40 ?_
  refine bins_cons bins41 ?_
  refine bins_cons bins42 ?_
  refine bins_cons bins43 ?_
  refine bins_cons bins44 ?_
  refine bins_cons bins45 ?_
  refine bins_cons bins46 ?_
  refine bins_cons bins47 ?_
  refine bins_cons bins48 ?_
  refine bins_cons bins49 ?_
  rfl

end GapCover
