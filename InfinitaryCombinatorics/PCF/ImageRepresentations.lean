import InfinitaryCombinatorics.PCF.ImageCovering

/-!
# Pseudopowers retaining a prescribed ideal image

Eisworth, *Covering numbers and pcf theory*, Definition 5.5 and
the pseudopower comparisons in Theorem 3. Representations use
distinct labels, not an arbitrary multiset or a different ideal.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I Y : Type u} {a : I → Cardinal.{u}} {A : Ideal Y}
  {σ τ κ L ν : Cardinal.{u}}

/-- The domain of A fixes both the lower bound on the labels and
the upper bound on the number of factors. -/
def ImageRep (A : Ideal Y) (ν σ τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ ∃ (I : Type u) (a : I → Cardinal.{u}) (J : Ideal I),
    #I ≤ #Y ∧ Function.Injective a ∧ (∀ i, (a i).IsRegular) ∧
    (∀ i, #Y < a i) ∧ (∀ i, a i < ν) ∧ J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
    ExtendsImage A J ∧ (∀ ρ < ν, J.Eventually (fun i => ρ < a i)) ∧
    HasTrueCofinality (frame a J) (length τ)

noncomputable def imagePP (A : Ideal Y) (ν σ : Cardinal.{u}) : Cardinal.{u} :=
  sSup {τ | ImageRep A ν σ τ}

theorem ImageRep.gamma (h : ImageRep A ν σ τ) : GammaRep ν #Y σ τ := by
  obtain ⟨ht,I,a,J,hi,hj,hr,_,ha,hp,hc,_,he,h⟩ := h
  exact ⟨ht,I,a,J,hi,hj,hr,ha,hp,hc,he,h⟩

theorem ImageRep.le_pp (h : ImageRep A ν σ τ) (hn : ν ≠ 0) : τ ≤ imagePP A ν σ :=
  le_csSup (s := {ρ | ImageRep A ν σ ρ}) ⟨ν ^ #Y,fun _ h' => (ImageRep.gamma h').upper hn⟩ h

/-- The spectator domain of the product can be larger than the image
support. Extract a positive part of the actual range of the map. -/
theorem ImagePossible.extract (h : ImagePossible A a σ τ)
    (hr : ∀ i, (a i).IsRegular) (hin : Function.Injective a) (hk : #Y ≤ κ)
    (hmin : ∀ i, κ < a i) (hle : ∀ i, a i ≤ L) (ht : L < τ) :
    ∃ ν, κ < ν ∧ ν ≤ L ∧ ImageRep A ν σ τ := by
  obtain ⟨hτ,J,hj,hc,he,htcf⟩ := h
  obtain ⟨s⟩ := strict_scale_of_tcf hr htcf hτ
  obtain ⟨p,hp⟩ := he
  have he' : J.Eventually (· ∈ (range p)) :=
    hp _ (A.eventually_of_forall fun y => mem_range_self y)
  obtain ⟨ν,hν,hv,T,hT,hpos,ha,he''⟩ := extract_gamma_support hr hin hmin hle hj he' ht hτ s
  let K := J.restrictAlong (Subtype.val : T → I)
  have hK : K.IsProper := fun h => hpos (J.subset_small h fun i hi => ⟨⟨i,hi⟩,rfl,trivial⟩)
  obtain ⟨t⟩ := strict_restrict hr s T
  refine ⟨ν,hν,hv,hτ,T,fun i => a i.val,K,(mk_le_mk_of_subset hT).trans mk_range_le,
    hin.comp Subtype.val_injective,fun i => hr _,fun i => hk.trans_lt (hmin i.val),
    fun i => ha _ i.property,hK,complete_restrict hc T,
    (show ExtendsImage A J from ⟨p,hp⟩).restrict hpos,?_,tcf_of_scale _ hτ (t.toScale hK)⟩
  intro ρ hρ
  apply J.subset_small (he'' ρ hρ)
  rintro _ ⟨i,rfl,h⟩
  exact le_of_not_gt h

/-- The small products of Theorem 3 (2). An empty product cannot
contribute because its index set has no proper ideal. -/
def ImageSpectrum (A : Ideal Y) (L κ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {τ | ∃ (I : Type u) (a : I → Cardinal.{u}), #I ≤ κ ∧ Function.Injective a ∧
    (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧ (∀ i, a i ≤ L) ∧ ImagePossible A a σ τ}

def ImageValues (A : Ideal Y) (L κ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {r | ∃ ν, κ < ν ∧ ν ≤ L ∧ ν.IsSingular ∧ σ ≤ ν.ord.cof ∧ ν.ord.cof ≤ #Y ∧
    r = imagePP A ν σ}

/-- Cut at the actual threshold κ in the same representation. -/
theorem ImageRep.mem_spectrum (h : ImageRep A ν σ τ) (ht : #Y ≤ κ)
    (hk : κ < ν) (hl : ν ≤ L) : τ ∈ ImageSpectrum A L κ σ := by
  obtain ⟨hτ,I,a,J,hi,hin,hr,_,ha,hj,hc,he,htail,htcf⟩ := h
  let T := {i | κ < a i}
  have hv : J.Eventually (· ∈ T) := htail κ hk
  have hp : ¬ J.Small (· ∈ T) := fun h => hj (J.subset_small (J.union_small h hv)
    fun i _ => or_iff_not_imp_left.mpr id)
  obtain ⟨hm,hf⟩ := restrict_tcf hr hj hτ htcf hv
  exact ⟨T,fun i => a i.val,(mk_set_le T).trans (hi.trans ht),hin.comp Subtype.val_injective,
    fun i => hr _,fun i => i.property,fun i => (ha i.val).le.trans hl,hτ,_,hm,
    complete_restrict hc T,he.restrict hp,hf⟩


/-- Comparison with any enumeration of the full interval, without
assuming that the whole interval is progressive. -/
theorem imageSpectrum_product_le {B : Type u} {b : B → Cardinal.{u}}
    (h : τ ∈ ImageSpectrum A L κ σ) (hr : ∀ i, (b i).IsRegular)
    (hb : ∀ i, κ < b i) (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ L → ρ ∈ range b)
    (hs : 1 < σ) : τ ≤ imageCofinality A b σ := by
  obtain ⟨I,a,hi,_,hr',ha,hb',hposs⟩ := h
  choose p he using fun i => hall _ (hr' i) (ha i) (hb' i)
  exact (hposs.map p (fun i => (he i).symm) hr
    (fun j => (mk_subtype_le _).trans_lt (hi.trans_lt (hb j)))).product_le hr hs

theorem imageSpectrum_bdd (A : Ideal Y) (hL : L ≠ 0) :
    BddAbove (ImageSpectrum A L κ σ) := by
  refine ⟨L ^ κ,?_⟩
  rintro τ ⟨I,a,hi,_,_,_,ha,_,J,_,_,_,ht⟩
  have hu := ht.cardinal_le_of_cofinalFamily (fun x : Section a => x)
    (fun g => ⟨g, (frame a J).eventuallyLe_refl g⟩)
  calc
    τ ≤ #(Section a) := (mk_length_level τ).symm.trans_le hu
    _ = Cardinal.prod (fun i => #(Point (a i))) := mk_pi _
    _ ≤ Cardinal.prod (fun _ : I => L) := Cardinal.prod_le_prod _ _ fun i =>
      (mk_ord_toType _).trans_le (ha i)
    _ = L ^ #I := prod_const' _ _
    _ ≤ L ^ κ := power_le_power_left hL hi

theorem imageSpectrum_base (hj : A.IsProper) (hk : ℵ₀ ≤ κ) (hl : κ < L) :
    L ≤ sSup (ImageSpectrum A L κ σ) := by
  by_contra! h
  let ξ := max κ (sSup (ImageSpectrum A L κ σ))
  have hk' : κ ≤ ξ := le_max_left _ _
  have hρ := isRegular_succ (hk.trans hk')
  let a : PUnit.{u+1} → Cardinal.{u} := fun _ => Order.succ ξ
  have hm : Order.succ ξ ∈ ImageSpectrum A L κ σ := by
    refine ⟨_,a,by simpa using one_lt_aleph0.le.trans hk,
      fun _ _ _ => Subsingleton.elim _ _,fun _ => hρ,fun _ => Order.lt_succ_of_le hk',
      fun _ => Order.succ_le_of_lt (max_lt hl h),hρ,_,
      Ideal.excludePoint_isProper PUnit.unit,?_,?_,principal_tcf a (fun _ => hρ) PUnit.unit⟩
    · intro X _ f h hn
      obtain ⟨x,hx⟩ := mem_iUnion.mp (show PUnit.unit ∈ ⋃ x, f x from hn)
      exact h x hx
    · exact ⟨fun _ => PUnit.unit, fun _ h' h => hj (A.subset_small h' fun _ _ => h)⟩
  exact (Order.lt_succ_of_le (show sSup (ImageSpectrum A L κ σ) ≤ ξ from le_max_right _ _)).not_ge
    (le_csSup (imageSpectrum_bdd A (hk.trans_lt hl).ne_bot) hm)

/-- The two small-product expressions in Eisworth, Theorem 3.
Neither completeness of A nor regularity of σ is needed for this part. -/
theorem imageSpectrum_eq (hj : A.IsProper) (hk : ℵ₀ ≤ κ) (ht : #Y ≤ κ) (hl : κ < L) :
    sSup (ImageSpectrum A L κ σ) = L + sSup (ImageValues A L κ σ) := by
  have hb : BddAbove (ImageSpectrum A L κ σ) := imageSpectrum_bdd A (hk.trans_lt hl).ne_bot
  have hub : sSup (ImageSpectrum A L κ σ) ∈ upperBounds (ImageValues A L κ σ) := by
    rintro r ⟨ν,hν,hv,_,_,_,rfl⟩
    exact csSup_le' (s := {τ | ImageRep A ν σ τ})
      fun _ h' => le_csSup hb (ImageRep.mem_spectrum h' ht hν hv)
  rw [add_eq_max (hk.trans hl.le)]
  refine le_antisymm (csSup_le' ?_) (max_le (imageSpectrum_base hj hk hl) (csSup_le' hub))
  rintro τ ⟨I,a,_,hin,hr,hmin,hle,hposs⟩
  rcases le_or_gt τ L with h | h
  · exact h.trans (le_max_left _ _)
  obtain ⟨ν,hν,hv,hτ⟩ := hposs.extract hr hin ht hmin hle h
  obtain ⟨lo,hi⟩ := hτ.gamma.cof_bounds
  have sing : ν.IsSingular := ⟨hk.trans hν.le,(hi.trans_lt (ht.trans_lt hν)).ne⟩
  exact (hτ.le_pp sing.pos.ne').trans ((le_csSup ⟨_,hub⟩
    ⟨ν,hν,hv,sing,lo,hi,rfl⟩).trans (le_max_right _ _))

end InfinitaryCombinatorics.PCF
