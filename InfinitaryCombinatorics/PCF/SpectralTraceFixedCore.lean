import InfinitaryCombinatorics.PCF.SpectralTraceLimit

/-!
# Every common core below a regular accumulation is fixed

Use a single interval of regulars to bound all the cofinality-complete
representations at a nonfixed base.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- The upper bound here does not assume that the original factors
themselves approach the smaller core. -/
theorem TraceCore.fixed (h : TraceCore a μ δ)
    (wide : lift.{u+1} δ < #{ν // FirstTrace a μ ν}) :
    ℵ_ δ.ord = δ := by
  have hm := h.1
  rcases (le_aleph_ord δ).eq_or_lt with eq|gt
  · exact eq.symm
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hm.aleph0_le
  have lt := lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt gt))
  have hw : ℵ₀ ≤ α.card :=
    (Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr ((hα.symm ▸ hm : (ℵ_ α).IsSingular).isSuccLimit_of_aleph))).trans
      (Ordinal.cof_le_card _)
  obtain ⟨D,c,hd,hc,hg,_,hint,all⟩ := full_aleph_interval hα hw
  have cp (i) := hd.trans_lt (hg i)
  have sub (ρ) (p : FirstTrace a μ ρ) : Possible c ρ := by
    obtain ⟨_,_,reg,J,b,K,_,_,hr,hp,hb,hk,_,tail,tcf,_⟩ := h.2.2.2.2.2 ρ p
    let T := {i | α.card < b i}
    obtain ⟨ok,t⟩ := restrict_tcf hr hk reg tcf (S := T) (tail _ lt)
    have pos := possible_of_tcf (fun i : T => hr i.val) ok reg t
    apply possible_of_progressive hc cp _ (fun i => (mk_set_le T).trans_lt (hp i.val)) pos
    intro i
    obtain ⟨j,hj⟩ := all _ (hr i.val) i.property (hb i.val)
    exact hj ▸ possible_coordinate c hc j
  have lo : lift.{u+1} δ < #{ρ // Possible c ρ} :=
    wide.trans_le (mk_le_of_injective (f := fun x : {ρ // FirstTrace a μ ρ} =>
      (⟨x.val,sub _ x.property⟩ : {ρ // Possible c ρ}))
      (fun _ _ e => Subtype.ext (congrArg (Subtype.val : {ρ // Possible c ρ} → _) e)))
  have hs := hm.isSuccLimit
  have low := hs.succ_lt (hs.succ_lt (hs.succ_lt (hs.succ_lt (hd.trans_lt lt))))
  exact False.elim <| lo.not_ge ((hint.spectrum_size_lt hc cp).trans (lift_lt.mpr low)).le

end InfinitaryCombinatorics.PCF
