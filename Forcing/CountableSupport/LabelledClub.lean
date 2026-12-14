import YesMetaZFC.SetTheory.FinitaryClub
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd

/-! Adapted from YesMetaZFC, SetTheory/BinaryWitnessClub.lean (Apache-2.0).
The operation label now selects a parameter from an arbitrary internally
countable set. Labels need not belong to the ambient set of the club. -/

namespace InfinitaryCombinatorics.CountableSupport
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.ZFC
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M) (hE : Extensional M) {n : Nat} (φ : UnarySchema (n+1+2))

set_predicate Label_d / label_m (e:assign[n] ω l F x) in M using I, hE, φ :=
  ⟪∃ s t a b, fseq_end_sat_l(ω, F, s, b) ∧ fseq_end_sat_l(ω, s, t, a) ∧
    pred_sat_l(consₛ(b, consₛ(a, consₛ(l, e))), x)⟫
end

theorem labelled_club (I : 𝒞.Interpretation M) (hZFC : M.Models ZFC) {ω X C T} (hω : M.IsOmega ω)
    (hT : M.CardinalLessOrEqual I T ω) (hC : Cc_club_d I ω X C) {n} (φ : UnarySchema (n+1+2)) (ρ : Env M n) :
    ∃ V, Cc_club_d I ω X V ∧ ∀ N, M.mem N V → M.mem N C ∧
      ∀ l a b, M.mem l T → M.mem a N → M.mem b N → (∃ x, M.mem x X ∧ φ.denote (((ρ.push l).push a).push b) x) →
        ∃ x, M.mem x N ∧ φ.denote (((ρ.push l).push a).push b) x := by
  classical
  have hZF := models_zf_l hZFC
  by_cases hX : ∃ u, M.mem u X
  · obtain_dep ⟨u, hu⟩ := hX
    obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω X
    obtain_dep ⟨D, hD⟩ := ZF.exists_cartesianProduct hZF I T S
    let η := ((ρ.push ω).push X).push u
    let ψ : BinarySchema (n+3) := {
      code := closedₛ .existsE (.existsE (.conj (𝒞.code (.bound 3) (.bound 1) .newest)
        (.disj (label_m (𝒞 := 𝒞) φ (fun i => .bound ⟨i.val+7, by omega⟩) (.bound 6) (.bound 1) .newest (.bound 2))
          (.conj (.neg (.existsE (.conj (.mem .newest (.bound 6))
            (label_m (𝒞 := 𝒞) φ (fun i => .bound ⟨i.val+8, by omega⟩) (.bound 7) (.bound 2) (.bound 1) .newest))))
            (Formula.extensionalEq (.bound 2) (.bound 4)))))) }
    have hψ k x : ψ.denote η k x ↔ ∃ l F, I.Codes k l F ∧
        (Label_d I φ ρ ω l F x ∨ ((¬ ∃ y, M.mem y X ∧ Label_d I φ ρ ω l F y) ∧ x = u)) := by
      simp only [schema_eval, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        I.realizes, Formula.satisfies_disj_iff, label_sat_l I hZF.1, Formula.satisfies_neg_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1]
      rfl
    obtain_dep ⟨K, hK, hk⟩ := uniformize_formula_l I hZFC ψ η (X := D) (Y := X) (by
      intro k hk
      obtain_dep ⟨l, _, F, _, hk⟩ := (hD k).mp hk
      by_cases h : ∃ x, M.mem x X ∧ Label_d I φ ρ ω l F x
      · obtain_dep ⟨x, hx, hw⟩ := h
        exact ⟨x, hx, (hψ k x).mpr ⟨l, F, hk, Or.inl hw⟩⟩
      · exact ⟨u, hu, (hψ k u).mpr ⟨l, F, hk, Or.inr ⟨h, rfl⟩⟩⟩)
    obtain_dep ⟨V, hV, hv⟩ := fc_club_refine_l I hZFC hω hS hD hK hT hC
    refine ⟨V, hV, fun N hN => ⟨((hv N).mp hN).1, fun l a b hl ha hb hex => ?_⟩⟩
    have hNX := (hC.members N ((hv N).mp hN).1).1
    obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
    have hEmpty : M.IsSetFunctionFromTo I o o N :=
      ⟨(Structure.IsSequenceOfLength.empty I ho).2.1, (Structure.IsSequenceOfLength.empty I ho).2.2,
        fun i hi => (ho i hi).elim⟩
    obtain_dep ⟨m, s, hm, hs, hsa⟩ := ZF.fseq_end_exists_l I hZF hω hoω hEmpty ha
    obtain_dep ⟨v, F, hvω, hF, hFb⟩ := ZF.fseq_end_exists_l I hZF hω hm hs hb
    obtain_dep ⟨k, hko⟩ := I.total l F
    obtain_dep ⟨x, _, hkx⟩ := hK.2.2 k ((hD k).mpr
      ⟨l, hl, F, (hS F).mpr ⟨v, hvω, hF.mono_target_l I hNX⟩, hko⟩)
    have hxN := ((hv N).mp hN).2 x ⟨v, F, l, k, hvω, hF, hl, hko, hkx⟩
    obtain_dep ⟨l', F', hk', hx⟩ := (hψ k x).mp (hk k x hkx)
    obtain ⟨rfl, rfl⟩ := I.injective hko hk'
    have env_eq : (⟨Surface.sp_cons b (Surface.sp_cons a (Surface.sp_cons l ρ.bound)), ρ.free⟩ : Env M (n+1+2)) =
        ((ρ.push l).push a).push b := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))), rfl⟩
    rcases hx with ⟨s', t', a', b', hFb', hsa', hx⟩ | hx
    · obtain ⟨rfl, rfl⟩ := fseq_end_unique_l I hZF.1 hFb hFb'
      obtain ⟨_, rfl⟩ := fseq_end_unique_l I hZF.1 hsa hsa'
      exact ⟨x, hxN, env_eq ▸ hx⟩
    · obtain_dep ⟨y, hy, hφ⟩ := hex
      exact (hx.1 ⟨y, hy, s, o, a, b, hFb, hsa, env_eq.symm ▸ hφ⟩).elim
  · exact ⟨C, hC, fun N hN => ⟨hN, fun _ a _ _ ha _ _ => (hX ⟨a, (hC.members N hN).1 a ha⟩).elim⟩⟩

end InfinitaryCombinatorics.CountableSupport
