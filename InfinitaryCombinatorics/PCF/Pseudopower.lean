import InfinitaryCombinatorics.PCF.Singular

/-! Pseudopowers in the sense of Shelah, Sh:666, Definition 1.2.
A strictly increasing enumeration codes a set of regulars. The ideal
may be any proper ideal containing all bounded subsets. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ ρ μ ν : Cardinal.{u}}

/-- Sort and remove repetitions by taking the image of the initial ordinals
inside κ. In particular, the new domain still belongs to Type u. -/
theorem sorted_factors (hk : κ.IsSingular) :
    ∃ (S : Set (Point κ)) (a : S → Cardinal.{u}), #S ≤ κ.ord.cof ∧
      StrictMono a ∧ Factors a κ ∧ ∀ i, #S < a i := by
  classical
  obtain ⟨T,b,he,hb,hp⟩ := singular_factors hk
  let f (i : T) : Point κ := Ordinal.ToType.mk ⟨(b i).ord,ord_lt_ord.mpr (hb.below i)⟩
  let S := range f
  let a (x : S) := (Ordinal.ToType.mk.symm x.val).val.card
  have eq (x : S) : (a x).ord = (Ordinal.ToType.mk.symm x.val).val ∧ ∃ i, a x = b i := by
    obtain ⟨_,i,rfl⟩ := x
    simp only [a, f, OrderIso.symm_apply_apply, card_ord]
    exact ⟨trivial,i,rfl⟩
  have hm : StrictMono a := by
    intro x y h
    apply ord_lt_ord.mp
    rw [(eq x).1,(eq y).1]
    exact Ordinal.ToType.mk.symm.strictMono (show x.val < y.val from h)
  have size : #S ≤ #T := mk_range_le
  refine ⟨S,a,size.trans_eq he,hm,⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨i,h⟩ := (eq x).2
    rw [h]
    exact hb.regular i
  · intro x
    obtain ⟨i,h⟩ := (eq x).2
    rw [h]
    exact hb.below i
  · intro r h
    obtain ⟨i,hi⟩ := hb.tend r h
    let x : S := ⟨f i,mem_range_self i⟩
    have hx : a x = b i := by simp only [x,a,f,OrderIso.symm_apply_apply,card_ord]
    exact ⟨x,fun y hy => (hi i le_rfl).trans_le (hx.ge.trans (hm.monotone hy))⟩
  · intro x
    obtain ⟨i,h⟩ := (eq x).2
    exact size.trans_lt ((hp i).trans_eq h.symm)

def Represented (κ ρ μ : Cardinal.{u}) : Prop :=
  μ.IsRegular ∧ ∃ (S : Set (Point κ)) (a : S → Cardinal.{u}) (J : Ideal S),
    #S ≤ ρ ∧ StrictMono a ∧ Factors a κ ∧ (∀ i, #S < a i) ∧ J.IsProper ∧
    (∀ i, J.Eventually (fun j => i ≤ j)) ∧ HasTrueCofinality (frame a J) (length μ)

noncomputable def ppAt (κ ρ : Cardinal.{u}) : Cardinal.{u} :=
  sSup {μ | Represented κ ρ μ}

noncomputable def pseudopower (κ : Cardinal.{u}) := ppAt κ κ.ord.cof

theorem represented_exists (hk : κ.IsSingular) (hρ : κ.ord.cof ≤ ρ) :
    ∃ μ, Represented κ ρ μ := by
  obtain ⟨S,a,hS,hm,ha,hp⟩ := sorted_factors hk
  obtain ⟨μ,U,hμ,hu,hU,ht⟩ := ha.tail_tcf (hS.trans_lt hk.cof_ord_lt)
  exact ⟨μ,hμ,S,a,U,hS.trans hρ,hm,ha,hp,hu.isProper,hU,ht⟩

theorem Represented.bounds (h : Represented κ ρ μ) :
    Order.succ κ ≤ μ ∧ μ ≤ κ ^ ρ := by
  obtain ⟨_,S,a,J,hs,_,ha,hp,hj,ht,hm⟩ := h
  have hn : Nonempty S := by
    by_contra! h
    exact hj (J.subset_small J.empty_small fun i => isEmptyElim i)
  obtain ⟨i⟩ := hn
  have hi := (hp i).trans (ha.below i)
  have hu := hm.cardinal_le_of_cofinalFamily (fun x : Section a => x)
    (fun g => ⟨g, (frame a J).eventuallyLe_refl g⟩)
  have hle : μ ≤ #(Section a) := (mk_length_level μ).symm.trans_le hu
  exact ⟨Order.succ_le_of_lt (ha.tail_lower hi hj ht hm),
    hle.trans (ha.power_bound.trans (power_le_power_left (zero_le.trans_lt hi).ne' hs))⟩

theorem ppAt_bounds (hk : κ.IsSingular) (hρ : κ.ord.cof ≤ ρ) :
    Order.succ κ ≤ ppAt κ ρ ∧ ppAt κ ρ ≤ κ ^ ρ := by
  obtain ⟨μ,h⟩ := represented_exists hk hρ
  have hu : ∀ x ∈ {ν | Represented κ ρ ν}, x ≤ κ ^ ρ := fun _ hx =>
    (Represented.bounds hx).2
  exact ⟨h.bounds.1.trans (le_csSup ⟨_,hu⟩ (show μ ∈ {ν | Represented κ ρ ν} from h)),
    csSup_le ⟨μ,h⟩ hu⟩

theorem ppAt_mono (hk : κ.IsSingular) (hρ : κ.ord.cof ≤ ρ) (hle : ρ ≤ ν) :
    ppAt κ ρ ≤ ppAt κ ν := by
  obtain ⟨μ,h⟩ := represented_exists hk hρ
  apply csSup_le (s := {x | Represented κ ρ x}) ⟨μ,h⟩
  rintro x ⟨hx,S,a,J,hs,rest⟩
  apply le_csSup (s := {x | Represented κ ν x}) (a := x)
  · exact ⟨κ ^ ν,fun _ hy => (Represented.bounds hy).2⟩
  · exact ⟨hx,S,a,J,hs.trans hle,rest⟩

theorem pseudopower_of_sch (hk : κ.IsSingular) (h : κ ^ κ.ord.cof = Order.succ κ) :
    pseudopower κ = Order.succ κ :=
  le_antisymm ((ppAt_bounds hk le_rfl).2.trans_eq h) (ppAt_bounds hk le_rfl).1

theorem pseudopower_of_gch (hk : κ.IsSingular) (hl : κ.IsStrongLimit)
    (hg : 2 ^ κ = Order.succ κ) : pseudopower κ = Order.succ κ :=
  pseudopower_of_sch hk ((singular_strong_limit_power hk hl).trans hg)

end InfinitaryCombinatorics.PCF
