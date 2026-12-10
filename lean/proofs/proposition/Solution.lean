-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Geometry.Permutohedra.IrredundantAtomSizes

private def rossiSpectrum_cutIso (n : ℕ) : RossiSpectrum.CutChain n ≃o Rossi.CutChain n where
  toFun x := ⟨x.cuts, x.proper, x.comparable⟩
  invFun x := ⟨x.cuts, x.proper, x.comparable⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_rel_iff' := Iff.rfl

private def rossiSpectrum_faceIso (n : ℕ) : RossiSpectrum.Face n ≃o Rossi.Face n :=
  (rossiSpectrum_cutIso n).withBotCongr

private theorem rossiSpectrum_rank_eq {n : ℕ} (x : RossiSpectrum.Face n) :
    Rossi.rank (rossiSpectrum_faceIso n x) = RossiSpectrum.rank x := by
  cases x using WithBot.recBotCoe <;> rfl

private theorem rossiSpectrum_map_family {α β : Type*}
    [SemilatticeSup α] [OrderBot α] [SemilatticeSup β] [OrderBot β]
    (e : α ≃o β) {x : α} {k : ℕ} (h : RossiSpectrum.HasIrredundantFamily x k) :
    RossiSpectrum.HasIrredundantFamily (e x) k := by
  obtain ⟨A, hcard, hatom, hjoin, hproper⟩ := h
  let emb := e.toEquiv.toEmbedding
  have map_join (C : Finset α) : (C.map emb).sup id = e (C.sup id) := by
    rw [Finset.sup_map]
    exact (map_finset_sup e C id).symm
  refine ⟨A.map emb, by simpa only [Finset.card_map] using hcard, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact (e.isAtom_iff a).2 (hatom a ha)
  · rw [map_join, hjoin]
  · intro B hB
    let C := B.map e.toEquiv.symm.toEmbedding
    have map_back : C.map emb = B := by
      ext b
      simp only [C, emb, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hmapped : C.map emb ⊂ A.map emb := by
      rw [map_back]
      exact hB
    have hC : C ⊂ A := Finset.map_ssubset_map.mp hmapped
    rw [← map_back, map_join]
    exact e.lt_iff_lt.2 (hproper C hC)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn x hx k
  let e := rossiSpectrum_faceIso n
  have hrank : Rossi.rank (e x) = RossiSpectrum.rank x := rossiSpectrum_rank_eq x
  have hx' : 2 ≤ Rossi.rank (e x) := by rwa [hrank]
  have spectrum : RossiSpectrum.HasIrredundantFamily (e x) k ↔
      2 ≤ k ∧ (k : ℤ) ≤ RossiSpectrum.rank x := by
    simpa only [RossiSpectrum.HasIrredundantFamily, hrank] using
      (Rossi.exact_spectrum n hn (e x) hx' k)
  constructor
  · intro h
    exact spectrum.mp (rossiSpectrum_map_family e h)
  · intro h
    simpa only [OrderIso.symm_apply_apply] using
      (rossiSpectrum_map_family e.symm (spectrum.mpr h))
