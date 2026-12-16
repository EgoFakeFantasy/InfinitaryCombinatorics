import InfinitaryCombinatorics.PCF.FreeSpectrum
import InfinitaryCombinatorics.PCF.PointwiseCover
import InfinitaryCombinatorics.PCF.StrongGenerators

/-!
# Localization in the spectrum of a progressive family

Abraham–Magidor, *Cardinal Arithmetic*, Theorem 6.6. Instead of assuming
any size bound on the spectrum, we isolate the cofinalities witnessed on
small supports. They are closed under short compositions. The no-free
sequence theorem gives them a maximum; removing its generator allows
descent if a larger label were visible only on a large support.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {c : Y → Cardinal.{u}} {κ τ ν : Cardinal.{u}} {S T : Set X}

/-- Cofinalities realized on a subset of S of cardinality at most κ. -/
def SmallOn (b : X → Cardinal.{u}) (κ : Cardinal.{u}) (S : Set X) (τ : Cardinal.{u}) : Prop :=
  ∃ T ⊆ S, #T ≤ κ ∧ OnSupport b T τ

theorem SmallOn.onSupport (h : SmallOn b κ S τ) : OnSupport b S τ := by
  obtain ⟨_,ht,_,h⟩ := h
  exact h.mono ht

theorem SmallOn.mono (h : SmallOn b κ S τ) (he : S ⊆ T) : SmallOn b κ T τ := by
  obtain ⟨V,hv,hc,h⟩ := h
  exact ⟨V,hv.trans he,hc,h⟩

/-- A short composition stays on one small support, namely the union
of the supports used for the individual rows. -/
theorem SmallOn.compose (hk : ℵ₀ ≤ κ) (hy : #Y ≤ κ) (hr : ∀ x, (b x).IsRegular)
    (hp : ∀ x, κ < b x) (hc : ∀ y, SmallOn b κ S (c y)) (h : Possible c τ) :
    SmallOn b κ S τ := by
  choose B hs hb ho using hc
  let V := ⋃ y, B y
  refine ⟨V,iUnion_subset hs,union_size hk hy hb,(possible_restrict_iff hr V).mp ?_⟩
  exact possible_of_possible (fun x : V => hr x.val) (fun x => hy.trans_lt (hp x.val))
    (fun y => (possible_restrict_iff hr V).mpr ((ho y).mono (subset_iUnion B y))) h

theorem SmallOn.possible (h : SmallOn b κ S τ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, κ < a i) (hb : ∀ x, Possible a (b x)) : Possible a τ := by
  obtain ⟨T,_,ht,ho⟩ := h
  exact possible_of_possible hr (fun i => ht.trans_lt (hp i)) (fun x : T => hb x.val)
    ((possible_restrict_iff (fun x => (hb x).1) T).mpr ho)

/-- Small supports already attain a common maximum. No bound on the
number of labels, or progressivity of the whole b-family, is used here. -/
theorem smallOn_maximum (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, κ < a i) (hb : ∀ x, Possible a (b x)) (hs : S.Nonempty) :
    ∃ τ, IsGreatest {ν | SmallOn b κ S ν} τ := by
  classical
  have hreg (x) := (hb x).1
  have high {ν} (h : Possible a ν) : κ < ν := by
    obtain ⟨i,h'⟩ := h.lower hr
    exact (hp i).trans_le h'
  let D := {ν // SmallOn b κ S ν}
  obtain ⟨x,hx⟩ := hs
  have h0 : SmallOn b κ S (b x) := by
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,(completeOn_aleph0_iff hreg).mp
      (CompleteOn.coordinate hreg (mem_singleton x))⟩
    rw [mk_singleton]
    exact one_lt_aleph0.le.trans hk
  by_contra hn
  have grow (ν) (hν : SmallOn b κ S ν) : ∃ t : D, ν < t.val := by
    by_contra! h
    exact hn ⟨ν,hν,fun t ht => h ⟨t,ht⟩⟩
  let E := Point (Order.succ κ)
  have step (i : E) (v : Iio i → D) :
      ∃ t : D, ∀ ν, Possible (fun y => (v y).val) ν → ν < t.val := by
    have hl := Order.le_of_lt_succ (initial_small i)
    have vp (y) := (v y).property.possible hr hp hb
    have vr (y) := (vp y).1
    by_cases he : Nonempty (Iio i)
    · have hw := (pointwise_maximum (a := fun y => (v y).val) vr
        (fun y => hl.trans_lt (high (vp y)))).1
      obtain ⟨t,ht⟩ := grow _ (SmallOn.compose hk hl hreg (fun x => high (hb x))
        (fun y => (v y).property) hw)
      exact ⟨t,fun _ h => h.le_pointwise.trans_lt ht⟩
    refine ⟨⟨_,h0⟩,fun _ h => ?_⟩
    obtain ⟨y,_⟩ := h.lower vr
    exact (he ⟨y⟩).elim
  choose F hF using step
  let W : WellFounded ((· < ·) : E → E → Prop) := wellFounded_lt
  let G (i : E) (v : ∀ j, j < i → D) := F i (fun y => v y.val y.property)
  let d : E → D := W.fix (C := fun _ => D) G
  have eq (i : E) : d i = F i (fun y => d y.val) := W.fix_eq (C := fun _ => D) G i
  let u (i : E) := (d i).val
  have hu (i) : Possible a (u i) := (d i).property.possible hr hp hb
  obtain ⟨i,ν,hν,h⟩ := spectrum_no_long_free hk hi hr hp hu
  have hl := hF i (fun y => d y.val) ν ((possible_restrict_iff (fun j => (hu j).1) _).mpr h)
  rw [← eq i] at hl
  exact hν.not_gt hl

/-- If the full row family is progressive, a maximum computed using
only small supports is already the maximum on the given support. -/
theorem smallOn_isGreatest (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, κ < a i) (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x)
    (hm : IsGreatest {ρ | SmallOn b κ S ρ} ν) :
    IsGreatest {ρ | OnSupport b S ρ} ν := by
  classical
  have hreg (x) := (hb x).1
  have hmem : SmallOn b κ S ν := hm.1
  refine ⟨hmem.onSupport,?_⟩
  intro τ hτ
  change OnSupport b S τ at hτ
  by_contra! hlt
  let D := {ρ | ∃ T ⊆ S, OnSupport b T τ ∧ IsGreatest {ξ | SmallOn b κ T ξ} ρ}
  obtain ⟨ρ,⟨T,hT,hτ',hρ⟩,hmin⟩ := Cardinal.lt_wf.has_min D ⟨ν,S,Subset.rfl,hτ,hm⟩
  have htop : SmallOn b κ T ρ := hρ.1
  have hρτ : ρ < τ := (hm.2 (htop.mono hT)).trans_lt hlt
  obtain ⟨U,hu,_,ht⟩ := htop.onSupport
  obtain ⟨B,hB⟩ := progressive_generator hreg hx
    (show Possible b ρ from ⟨((possible_restrict_iff hreg T).mpr htop.onSupport).1,U,hu,ht⟩)
  have hrest : OnSupport b (T \ B) τ := by
    obtain ⟨V,hv,hn,hv'⟩ := hτ'
    have hs := positive_threshold b hv hv' (Order.succ_le_of_lt hρτ) B.Mem hB.small
    refine ⟨V,hv,fun h => hn (V.subset_small (V.union_small hs h) ?_),hv'⟩
    intro i hi'
    exact or_iff_not_imp_left.mpr fun h' => ⟨hi',h'⟩
  have hne : (T \ B).Nonempty := by
    obtain ⟨x,_⟩ := ((possible_restrict_iff hreg _).mpr hrest).lower (fun x => hreg x.val)
    exact ⟨x.val,x.property⟩
  obtain ⟨ρ',hρ'⟩ := smallOn_maximum hk hi hr hp hb hne
  have htop' : SmallOn b κ (T \ B) ρ' := hρ'.1
  have he : ρ' < ρ := by
    apply (hρ.2 (htop'.mono diff_subset)).lt_of_ne
    rintro rfl
    apply (support_test hreg hx hB).mp htop'.onSupport
    exact (belowIdeal b _).subset_small (belowIdeal b _).empty_small fun _ h => h.1.2 h.2
  exact hmin ρ' ⟨_,diff_subset.trans hT,hrest,hρ'⟩ he

/-- Abraham–Magidor, Theorem 6.6. Localize at each specified label,
not only the maximum, without assuming |X| < min a. -/
theorem spectrum_localization (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x) (h : Possible b τ) :
    SmallOn b #I univ τ := by
  classical
  have hreg (x) := (hb x).1
  cases finite_or_infinite I with
  | inl hf =>
    have hfin : (range b).Finite := (finite_range a).subset (by
      rintro _ ⟨x,rfl⟩
      exact (finite_possible_iff a hr _).mp (hb x))
    rcases ((completePossible_aleph0_iff hreg).mpr h).coordinate_or_limit hreg hx with
      ⟨x,rfl⟩ | ⟨_,hl,_⟩
    · obtain ⟨i,_⟩ := (hb x).lower hr
      exact ⟨{x},subset_univ _,by simpa only [mk_singleton] using mk_set_le ({i} : Set I),
        (completeOn_aleph0_iff hreg).mp (CompleteOn.coordinate hreg (mem_singleton x))⟩
    exact (hl.infinite hfin).elim
  | inr hi =>
    obtain ⟨B,hB⟩ := progressive_generator hreg hx h
    have h' : OnSupport b B τ := by
      obtain ⟨_,U,hu,ht⟩ := h
      exact ⟨U,hu,ultra_generator hreg hx hB hu ht,ht⟩
    obtain ⟨x,_⟩ := ((possible_restrict_iff hreg B).mpr h').lower (fun i => hreg i.val)
    have hk := aleph0_le_mk I
    obtain ⟨ν,hν⟩ := smallOn_maximum hk le_rfl hr hp hb
      (show B.Nonempty from ⟨x.val,x.property⟩)
    have ht := smallOn_isGreatest hk le_rfl hr hp hb hx hν
    have hm : ν ≤ τ := hB.possible_le hreg ((possible_restrict_iff hreg B).mpr ht.1)
    obtain rfl := le_antisymm hm (ht.2 h')
    exact (show SmallOn b #I B ν from hν.1).mono (subset_univ _)

/-- Closure under taking pcf of a progressive family of possible
cofinalities. Only progressivity in the respective products is needed. -/
theorem possible_of_progressive (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x) (h : Possible b τ) :
    Possible a τ :=
  (spectrum_localization hr hp hb hx h).possible hr hp hb

/-- Support-local form: outside S no bound relative to |X| is imposed. -/
theorem OnSupport.localize (h : OnSupport b S τ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x)) (hx : ∀ x ∈ S, #S < b x) :
    SmallOn b #I S τ := by
  have hreg (x) := (hb x).1
  obtain ⟨T,_,ht,ho⟩ := spectrum_localization hr hp (b := fun x : S => b x.val)
    (fun x => hb x.val) (fun x => hx x.val x.property) ((possible_restrict_iff hreg S).mpr h)
  exact ⟨Subtype.val '' T,image_subset_iff.mpr (fun x _ => x.property),mk_image_le.trans ht,
    (onSupport_image_local (Subtype.val : S → X) hreg T
      (fun x _ => (mk_set_le _).trans_lt (hx _ x.property))).mpr ho⟩

end InfinitaryCombinatorics.PCF
