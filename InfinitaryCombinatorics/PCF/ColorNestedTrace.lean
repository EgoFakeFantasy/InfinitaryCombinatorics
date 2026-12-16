import InfinitaryCombinatorics.PCF.NestedTerminalTrace

/-!
# Failure of self-return yields an actual nested subtrace in every stationary source of countable cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
theorem FiniteRowClub.nested_of_color (hf : FiniteRowClub k μ)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hn : ¬ CutSelfReturn (allLateCuts k) hd hu)
    (hS : PcfProject.Stationary S) (hs : ∀ i ∈ S, Order.cof (Iio i) = ℵ₀) :
    ∃ E ⊆ S, ∃ d, NestedTrace k μ G E d := by
  classical
  letI := point_nonempty hd
  have hn' := mt (cutSelfReturn_iff (allLateCuts.ultra (k := k)) hd hu).mpr hn
  unfold CutColorEdge at hn'
  obtain ⟨M,hl⟩ := not_forall.mp hn'
  obtain ⟨hM,hcol'⟩ := not_forall.mp hl
  letI : Fintype M := hM
  obtain ⟨f,hc'⟩ := not_forall.mp hcol'
  obtain ⟨D,hD⟩ := not_forall.mp hc'
  obtain ⟨hD,hcol⟩ := Classical.not_imp.mp hD
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hm : #M < Order.cof (Point δ) :=
    (mk_lt_aleph0_iff.mpr inferInstance).trans (hu.trans_eq hco.symm)
  obtain ⟨l,T,hT,ht,hc⟩ := exists_stationary_eqOn_const_of_small_codomain hcf
    (Cardinal.lift_lt.mpr hm) f (stationary_inter_isClub hcf hS hD)
  obtain ⟨A,hA,d,q⟩ := hf.trace_plateau hd hu h.large h.strict h.continuous h.vertical h.system ht
  have hsA : A ⊆ S := hA.trans (hT.trans inter_subset_left)
  obtain ⟨D',hd',h'⟩ := h.omission_front hd q
  refine ⟨A ∩ D',inter_subset_left.trans hsA,d,q.restrict
    (stationary_inter_isClub hcf q.stationary hd') inter_subset_left,
    fun _ hi => hs _ (hsA hi.1),fun i hi => h' i hi.2 (hs _ (hsA hi.1)) ?_⟩
  rintro ⟨U,hU,hUA⟩
  refine hcol ⟨⟨(i,U),hU⟩,(hT (hA hi.1)).2,U.eventually_mono hUA fun j hj => ?_⟩
  exact ⟨(hT (hA hj)).2,(show f j = l from hc (hA hj)).trans (hc (hA hi.1)).symm⟩

end InfinitaryCombinatorics.PCF
