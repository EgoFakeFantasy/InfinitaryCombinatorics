import InfinitaryCombinatorics.PCF.GammaIdealImages

/-!
# Γ-cofinality at arbitrary, possibly singular, support bounds

Eisworth, *Covering numbers and pcf theory*, Definition 1.3 and
Lemma 3.1. Use one family of rows for all strict supports. In particular
no supremum of < θ cardinals is assumed to stay below θ.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ ρ σ τ M : Cardinal.{u}}
  {D E : Set (Section a)}

def GammaCofinalStrict (a : I → Cardinal.{u}) (θ σ : Cardinal.{u}) (D : Set (Section a)) :=
  ∀ S : Set I, #S < θ → ∀ g : Section (fun i : S => a i.val),
    ∃ F : Set D, #F < σ ∧ ∀ i : S, ∃ d ∈ F, g i < d.val i.val

def GammaPossibleStrict (a : I → Cardinal.{u}) (θ σ τ : Cardinal.{u}) :=
  ∃ S : Set I, #S < θ ∧ CompletePossible (fun i : S => a i.val) σ τ

noncomputable def gammaCofinalityStrict (a : I → Cardinal.{u}) (θ σ : Cardinal.{u}) :=
  sInf {M | ∃ D : Set (Section a), #D ≤ M ∧ GammaCofinalStrict a θ σ D}

theorem gammaCofinalStrict_iff (hr : ∀ i, (a i).IsRegular) :
    GammaCofinalStrict a θ σ D ↔ ∀ ρ < θ, GammaCofinal a ρ σ D := by
  refine ⟨fun h _ hρ => (gammaCofinal_iff_partial hr).mpr fun S hs =>
    h S (hs.trans_lt hρ),fun h S hS => (gammaCofinal_iff_partial hr).mp (h _ hS) S le_rfl⟩

theorem gammaCofinalityStrict_succ (hr : ∀ i, (a i).IsRegular) :
    gammaCofinalityStrict a (Order.succ θ) σ = gammaCofinality a θ σ := by
  simp only [gammaCofinalityStrict,GammaCofinalStrict,gammaCofinality,
    gammaCofinal_iff_partial hr,Order.lt_succ_iff]

theorem gammaCofinalityStrict_spec (θ : Cardinal.{u}) (hr : ∀ i, (a i).IsRegular)
    (hs : 1 < σ) :
    IsLeast {M | ∃ D : Set (Section a), #D ≤ M ∧ GammaCofinalStrict a θ σ D}
      (gammaCofinalityStrict a θ σ) := by
  let P := {M | ∃ D : Set (Section a), #D ≤ M ∧ GammaCofinalStrict a θ σ D}
  obtain ⟨D,hD,hd⟩ := (gammaCofinality_spec #I hr hs).1
  have h : gammaCofinality a #I σ ∈ P :=
    ⟨D,hD,fun S _ => (gammaCofinal_iff_partial hr).mp hd S (mk_set_le S)⟩
  obtain ⟨M,hM,hmin⟩ := Cardinal.lt_wf.has_min P ⟨_,h⟩
  have he : IsLeast P M := ⟨hM,fun _ h => le_of_not_gt (hmin _ h)⟩
  exact (show gammaCofinalityStrict a θ σ = M from he.csInf_eq).symm ▸ he

theorem GammaCofinal.mono (h : GammaCofinal a θ σ D) (he : D ⊆ E) :
    GammaCofinal a θ σ E := by
  intro g S hS
  obtain ⟨F,hF,hf⟩ := h g S hS
  let p (d : D) : E := ⟨d.val,he d.property⟩
  refine ⟨p '' F,mk_image_le.trans_lt hF,fun i hi => ?_⟩
  obtain ⟨d,hd,hle⟩ := hf i hi
  exact ⟨_,mem_image_of_mem p hd,hle⟩

/-- At an arbitrary cutoff the upper bound needs only the size of
the index set or the cutoff itself, whichever is smaller. -/
theorem gammaCofinalityStrict_le_iff (hr : ∀ i, (a i).IsRegular) (hs : 1 < σ)
    (hin : ℵ₀ ≤ M) (hm : min #I θ ≤ M) :
    gammaCofinalityStrict a θ σ ≤ M ↔ ∀ ρ < θ, gammaCofinality a ρ σ ≤ M := by
  constructor
  · intro h ρ hρ
    obtain ⟨D,hD,hd⟩ := (gammaCofinalityStrict_spec θ hr hs).1
    exact (gammaCofinality_spec ρ hr hs).2
      ⟨D,hD.trans h,(gammaCofinalStrict_iff hr).mp hd _ hρ⟩
  intro h
  apply (gammaCofinalityStrict_spec θ hr hs).2
  by_cases hi : #I < θ
  · obtain ⟨D,hD,hd⟩ := (gammaCofinality_spec #I hr hs).1
    exact ⟨D,hD.trans (h _ hi),fun S _ =>
      (gammaCofinal_iff_partial hr).mp hd S (mk_set_le S)⟩
  rw [min_eq_right (le_of_not_gt hi)] at hm
  let r (x : Point θ) := (Ordinal.ToType.mk.symm x).val.card
  have hl (x : Point θ) : r x < θ := lt_ord.mp (Ordinal.ToType.mk.symm x).property
  choose P hP hp using fun x : Point θ => (gammaCofinality_spec (r x) hr hs).1
  refine ⟨⋃ x, P x,union_size hin ((mk_ord_toType θ).trans_le hm)
    (fun x => (hP x).trans (h _ (hl x))),(gammaCofinalStrict_iff hr).mpr ?_⟩
  intro ρ hρ
  let x : Point θ := Ordinal.ToType.mk ⟨ρ.ord,ord_lt_ord.mpr hρ⟩
  have he : r x = ρ := by simp [x,r]
  exact he ▸ (hp x).mono (subset_iUnion P x)

theorem GammaCofinalStrict.lower (h : GammaCofinalStrict a θ σ D)
    (hr : ∀ i, (a i).IsRegular) (hs : 0 < σ) (ht : GammaPossibleStrict a θ σ τ) :
    τ ≤ #D := by
  obtain ⟨S,hS,hc⟩ := ht
  have he : #(Point #S) = #S := mk_ord_toType _
  apply ImageCofinal.lower (A := Ideal.emptyOnly (Point #S)) (a := a) (σ := σ) (D := D)
  · rw [imageCofinal_empty_iff hr hs,he]
    exact (gammaCofinalStrict_iff hr).mp h _ hS
  · rw [imagePossible_empty_iff hr,he]
    exact ⟨S,le_rfl,hc⟩

/-- Eisworth Lemma 3.1 with no successor restriction on θ. -/
theorem gammaCofinalityStrict_eq (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) (ht : 1 < θ) :
    gammaCofinalityStrict a θ σ = sSup {τ | GammaPossibleStrict a θ σ τ} := by
  let W := {τ | GammaPossibleStrict a θ σ τ}
  have h1 := one_lt_aleph0.trans_le hs.aleph0_le
  obtain ⟨D,hD,hd⟩ := (gammaCofinalityStrict_spec θ hr h1).1
  have hb : BddAbove W := ⟨#D,fun _ h => hd.lower hr hs.pos h⟩
  refine le_antisymm ?_ (csSup_le' fun _ h => (hd.lower hr hs.pos h).trans hD)
  cases isEmpty_or_nonempty I with
  | inl hi =>
    apply (gammaCofinalityStrict_spec θ hr h1).2
    exact ⟨∅,by simp,fun _ _ _ => ⟨∅,by simpa using hs.pos,fun i => (hi.false i.val).elim⟩⟩
  | inr hi =>
    obtain ⟨i⟩ := hi
    have h : a i ≤ sSup W := le_csSup hb
      ⟨{i},(mk_singleton _).trans_lt ht,(completePossible_restrict_iff hr _).mpr
        (CompleteOn.coordinate hr (mem_singleton i))⟩
    refine (gammaCofinalityStrict_le_iff hr h1 ((hr i).aleph0_le.trans h)
      ((min_le_left _ _).trans ((hp i).le.trans h))).mpr ?_
    intro ρ hρ
    rw [gammaCofinality_eq ρ hr hp hs]
    refine csSup_le' ?_
    rintro τ ⟨S,hS,hc⟩
    exact le_csSup hb ⟨S,hS.trans_lt hρ,hc⟩

end InfinitaryCombinatorics.PCF
