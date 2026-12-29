import InfinitaryCombinatorics.MAD.UltrafilterDomination
import InfinitaryCombinatorics.Invariants.Cofinality
import Mathlib.Order.Filter.FilterProduct

/-!
# Cofinality of the natural-number ultrapower

The quotient order is mathlib's order on germs. We first identify the
cofinality of germs at any filter with the corresponding dominating
number. At an ultrafilter, unboundedness and domination coincide, and
the common cardinal is regular for every free ultrafilter.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal Filter

variable {ι : Type}

/-- A family of representatives dominates modulo a filter exactly when
its image is cofinal in the quotient. -/
theorem isCofinal_germ_range_iff (u : Filter ℕ) (g : ι → ℕ → ℕ) :
    IsCofinal (range fun i => (g i : Germ u ℕ)) ↔
      ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[u] g i := by
  constructor
  · intro co f
    obtain ⟨_,⟨i,rfl⟩,le⟩ := co (f : Germ u ℕ)
    exact ⟨i,Germ.coe_le.mp le⟩
  intro dom x
  refine Germ.inductionOn x fun f => ?_
  obtain ⟨i,le⟩ := dom f
  exact ⟨_,mem_range_self i,Germ.coe_le.mpr le⟩

theorem cof_germ_le_of_cover (u : Filter ℕ) (g : ι → ℕ → ℕ)
    (cover : ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[u] g i) :
    Order.cof (Germ u ℕ) ≤ #ι :=
  (Order.cof_le ((isCofinal_germ_range_iff u g).mpr cover)).trans mk_range_le

/-- The exact least cardinal when the filter is fixed throughout. -/
theorem cof_germ_isLeast (u : Filter ℕ) :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (g : I → ℕ → ℕ),
      #I = κ ∧ ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[u] g i} (Order.cof (Germ u ℕ)) := by
  constructor
  · obtain ⟨S,co,card⟩ := Order.exists_cof_eq (Germ u ℕ)
    have rep (x : Germ u ℕ) : ∃ f : ℕ → ℕ, (f : Germ u ℕ) = x :=
      Germ.inductionOn x fun f => ⟨f,rfl⟩
    choose g hg using fun i : S => rep i.val
    refine ⟨S,g,card,(isCofinal_germ_range_iff u g).mp ?_⟩
    intro x
    obtain ⟨b,hb,le⟩ := co x
    exact ⟨b,⟨⟨b,hb⟩,hg ⟨b,hb⟩⟩,le⟩
  rintro κ ⟨I,g,eq,dom⟩
  exact (cof_germ_le_of_cover u g dom).trans_eq eq

theorem cof_germ_eq_dominating (u : Filter ℕ) :
    Order.cof (Germ u ℕ) =
      Relational.dominating (Filter.EventuallyLE u : (ℕ → ℕ) → (ℕ → ℕ) → Prop) := by
  obtain ⟨I,g,card,cover⟩ := (cof_germ_isLeast u).1
  have dom : Relational.Dominates (Filter.EventuallyLE u) (range g) := by
    intro f
    obtain ⟨i,le⟩ := cover f
    exact ⟨g i,mem_range_self i,le⟩
  refine le_antisymm ?_ ((minimumSize_le dom).trans (mk_range_le.trans_eq card))
  obtain ⟨D,hd,eq⟩ := minimumSize_attained
    (P := Relational.Dominates (Filter.EventuallyLE u : (ℕ → ℕ) → (ℕ → ℕ) → Prop)) ⟨_,dom⟩
  refine (cof_germ_le_of_cover u (fun i : D => i.val) ?_).trans_eq eq
  intro f
  obtain ⟨b,hb,le⟩ := hd f
  exact ⟨⟨b,hb⟩,le⟩

theorem cof_germ_atTop : Order.cof (Germ (atTop : Filter ℕ) ℕ) = dominatingNumber := by
  have eq : (Filter.EventuallyLE atTop : (ℕ → ℕ) → (ℕ → ℕ) → Prop) =
      Invariants.EventuallyLE := by
    funext f g
    change (∀ᶠ n in atTop, f n ≤ g n) = (∃ N, ∀ n ≥ N, f n ≤ g n)
    exact propext eventually_atTop
  rw [cof_germ_eq_dominating,eq,Relational.dominating_eventuallyLE]

/-- At a fixed ultrafilter a smaller family has a simultaneous strict upper bound. -/
theorem strict_bound_of_lt_cof_germ (p : Ultrafilter ℕ) (g : ι → ℕ → ℕ)
    (small : #ι < Order.cof (Germ (p : Filter ℕ) ℕ)) :
    ∃ f : ℕ → ℕ, ∀ i, {n | g i n < f n} ∈ p := by
  have fail : ¬ ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[(p : Filter ℕ)] g i :=
    fun h => small.not_ge (cof_germ_le_of_cover _ g h)
  obtain ⟨f,hf⟩ := not_forall.mp fail
  refine ⟨f,fun i => ?_⟩
  have out : ∀ᶠ n in (p : Filter ℕ), ¬ f n ≤ g i n :=
    Ultrafilter.compl_mem_iff_notMem.mpr (fun h => hf ⟨i,h⟩)
  exact out.mono fun _ h => lt_of_not_ge h

theorem unbounded_iff_dominates_ultrafilter (p : Ultrafilter ℕ) (D : Set (ℕ → ℕ)) :
    Relational.Unbounded (Filter.EventuallyLE (p : Filter ℕ)) D ↔
      Relational.Dominates (Filter.EventuallyLE (p : Filter ℕ)) D := by
  constructor
  · intro unb f
    have fail : ¬ ∀ g ∈ D, g ≤ᶠ[(p : Filter ℕ)] f := fun h => unb ⟨f,h⟩
    obtain ⟨g,bad⟩ := not_forall.mp fail
    obtain ⟨hg,out⟩ := not_imp.mp bad
    have ev : ∀ᶠ n in (p : Filter ℕ), ¬ g n ≤ f n :=
      Ultrafilter.compl_mem_iff_notMem.mpr out
    exact ⟨g,hg,ev.mono fun _ h => (lt_of_not_ge h).le⟩
  rintro dom ⟨f,upper⟩
  obtain ⟨g,hg,le⟩ := dom (fun n => f n + 1)
  have bad : ∀ᶠ n in (p : Filter ℕ), f n + 1 ≤ f n :=
    Filter.EventuallyLE.trans le (upper g hg)
  obtain ⟨n,hn⟩ := bad.exists
  exact Nat.not_succ_le_self _ hn

theorem covDfin_le_cof_germ (p : FreeUltra) :
    covDfin ≤ Order.cof (Germ (p.val : Filter ℕ) ℕ) := by
  obtain ⟨I,g,card,dom⟩ := (cof_germ_isLeast (p.val : Filter ℕ)).1
  exact (covDfin_le_of_ultraCover (fun _ => p) g dom).trans_eq card

theorem cof_germ_le_dominatingNumber (p : FreeUltra) :
    Order.cof (Germ (p.val : Filter ℕ) ℕ) ≤ dominatingNumber := by
  obtain ⟨D,dom,card⟩ := exists_minimum_dominating
  refine (cof_germ_le_of_cover _ (fun i : D => i.val) ?_).trans_eq card
  intro f
  obtain ⟨g,hg,N,le⟩ := dom f
  have ev : ∀ᶠ n in atTop, f n ≤ g n := eventually_atTop.mpr ⟨N,le⟩
  exact ⟨⟨g,hg⟩,ev.filter_mono p.property⟩

theorem cof_germ_regular (p : FreeUltra) :
    (Order.cof (Germ (p.val : Filter ℕ) ℕ)).IsRegular := by
  let R : (ℕ → ℕ) → (ℕ → ℕ) → Prop := Filter.EventuallyLE (p.val : Filter ℕ)
  have inf : ℵ₀ ≤ Order.cof (Germ (p.val : Filter ℕ) ℕ) :=
    aleph0_lt_boundingNumber.le.trans (boundingNumber_le_covDfin.trans (covDfin_le_cof_germ p))
  rw [cof_germ_eq_dominating] at inf ⊢
  have eq : Relational.Unbounded R = Relational.Dominates R :=
    funext fun D => propext (unbounded_iff_dominates_ultrafilter p.val D)
  have dom : Relational.Dominates R Set.univ :=
    fun f => ⟨f,mem_univ _,Eventually.of_forall fun _ => le_rfl⟩
  have lower : Relational.bounding R ≤ (Relational.dominating R).ord.cof :=
    Relational.bounding_le_cof_dominating (R := R)
      (fun h k => Filter.EventuallyLE.trans h k) ⟨_,dom⟩ inf
  rw [Relational.bounding,eq] at lower
  exact ⟨inf,lower⟩

/-- A cover with few distinct ultrafilters contains an entire cofinal
family on one of them. The cardinal bound is on that fiber itself. -/
theorem ultraCover_cofinal_fiber (q : ι → FreeUltra) (g : ι → ℕ → ℕ)
    (cover : ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[((q i).val : Filter ℕ)] g i)
    (few : #(range q) < covDfin) :
    ∃ p ∈ range q, Order.cof (Germ (p.val : Filter ℕ) ℕ) ≤ #{i | q i = p} ∧
      IsCofinal (range fun i : {i // q i = p} => (g i.val : Germ (p.val : Filter ℕ) ℕ)) := by
  obtain ⟨p,hp,dom⟩ := ultraCover_dominating_fiber q g cover few
  have h : ∀ f : ℕ → ℕ, ∃ i : {i // q i = p}, f ≤ᶠ[(p.val : Filter ℕ)] g i.val := by
    intro f
    obtain ⟨i,eq,le⟩ := dom f
    exact ⟨⟨i,eq⟩,le⟩
  exact ⟨p,hp,cof_germ_le_of_cover _ (fun i : {i // q i = p} => g i.val) h,
    (isCofinal_germ_range_iff _ (fun i : {i // q i = p} => g i.val)).mpr h⟩

end InfinitaryCombinatorics.Invariants
