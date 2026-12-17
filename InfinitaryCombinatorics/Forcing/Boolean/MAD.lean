import InfinitaryCombinatorics.Forcing.Boolean.MADLower

/-! The checked ordinal for a computed MAD value is initial. A collapse
would give a smaller enumeration of the same maximal family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

theorem Point.ad_at (U : Point B) {κ : Cardinal} (h : MADValue B κ) :
    ADAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  obtain ⟨J,f,inf,size,ad,maximal⟩ := h.1
  have card : #J = κ := by
    apply size.antisymm
    by_contra! small
    obtain ⟨v,hv,escape⟩ := h.2 J inf small f ad
    have bad := maximal v hv
    simp only [escape,compl_bot,iInf_const] at bad
    exact U.bot (bad ▸ U.top)
  have lower : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      NotADSize_d U.pairs (U.proj naturals) μ := by
    let p (x : Name B) := value (args naturals x) (notADSize_m (.bound 0) (.bound 1))
    have read (x : Name B) : Reads (p x)
        (fun V => NotADSize_d V.pairs (V.proj naturals) (V.proj x)) := by
      intro V
      unfold p
      rw [← V.truth,notADSize_sat_l V.pairs V.extensional]
      rfl
    rw [ord_family]
    apply (Reads.allOf _ (p := p) (R := fun V x =>
      NotADSize_d V.pairs (V.proj naturals) x) read U).mp
    refine U.mono U.top (le_iInf fun i => le_of_points fun V _ => (read _ V).mpr ?_)
    change NotADSize_d V.pairs (V.proj naturals) (V.proj (ordName i.toOrd.val))
    rw [ord_family]
    have small := (mk_toType _).trans_lt (lt_ord.mp i.toOrd.prop)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (small.le.trans_eq card.symm)
    apply V.not_ad_size h _ (fun W a b eq =>
      Ordinal.ToType.mk.symm.injective (Subtype.ext (W.ord_injective eq))) small (f ∘ e)
    exact ⟨fun j => ad.1 _,fun a b ne => ad.2 _ _ (e.injective.ne ne)⟩
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans card.symm)
  have sep : ADNames (f ∘ e) :=
    ⟨fun j => ad.1 _,fun a b ne => ad.2 _ _ (e.injective.ne ne)⟩
  have upper := U.ad_maximal sep (Infinite.of_injective e.symm e.symm.injective) (by
    intro x hx
    apply bot_unique
    rw [← maximal x hx]
    refine le_iInf fun j => ?_
    obtain ⟨i,rfl⟩ := e.surjective j
    exact iInf_le (fun k => (infiniteValue (x ⊓ (f ∘ e) k))ᶜ) i)
  have eq : U.model.Equinumerous U.pairs (U.proj (ordName κ.ord))
      (U.proj (family fun i => real ((f ∘ e) i))) := by
    rw [ord_family]
    exact U.bijective_family _ _ (fun V a b hv =>
      Ordinal.ToType.mk.symm.injective (Subtype.ext (V.ord_injective hv))) (fun V => V.ad_injective sep)
  refine ⟨⟨U.ordinal _,?_⟩,⟨_,eq,upper⟩,lower⟩
  intro μ hm collapse
  exact lower μ hm _ (Structure.Equinumerous.trans (ZFC.models_zf_l U.models_zfc)
    U.pairs collapse eq) upper

end InfinitaryCombinatorics.Forcing.Boolean
