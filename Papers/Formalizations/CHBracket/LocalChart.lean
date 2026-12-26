import Formalizations.CHBracket.Coordinates
import Formalizations.CHBracket.ConcreteFront

/-!
# The exact address support in a cone

Every possible set is compact. It may be restricted into any iterated
perfect image. The first address is a genuine Sacks projection for
the purpose of meeting dense families of perfect conditions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable [OrderBot Λ]
namespace Coordinates
open Plan
variable (K : Coordinates Λ) (p : Full D)

def addr (q : Cone p) (x : A Λ) := K.view (pull q.property x)

theorem addr_cont (q : Cone p) : Continuous (K.addr p q) :=
  K.cont.comp (tri_pull q.property).cont

theorem smaller {q r : Cone p} (l : r ≤ q) : range (K.addr p r) ⊆ range (K.addr p q) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨pull (show r.val ≤ q.val from l) x,
    congrArg K.view (pull_comp (show r.val ≤ q.val from l) q.property x).symm⟩

theorem first_dep (q : Cone p) {x y : A Λ} :
    (K.addr p q x).1 = (K.addr p q y).1 ↔ x ⊥ = y ⊥ :=
  (tri_pull q.property).fiber (fun _ e => (not_lt_bot e).elim)

def chart : Chart (Cone p) where
  possible q := range (K.addr p q)
  mono _ _ l := K.smaller p l
  away q a := by
    let x : A Λ := fun _ _ => false
    let y : A Λ := fun _ _ => true
    by_cases h : (K.addr p q x).1 = a
    · exact ⟨_,mem_range_self y,fun e => Bool.false_ne_true
        (congrFun ((K.first_dep p q).mp (h.trans e.symm)) 0)⟩
    exact ⟨_,mem_range_self x,h⟩
  locate := by
    rintro q _ ⟨x,rfl⟩ n
    have e : {z | Close n (K.addr p q x) (K.view z)} ∈ 𝓝 (pull q.property x) :=
      (K.cont.tendsto _).eventually (Close.nhds _ _)
    obtain ⟨r,l,_,hr⟩ := subbox q.property e ∅
    exact ⟨⟨r,l.trans q.property⟩,l,fun _ ⟨y,hy⟩ => hy ▸ hr y⟩

theorem closed (q : Cone p) : IsClosed ((K.chart p).possible q) :=
  (isCompact_range (K.addr_cont p q)).isClosed

theorem rich (z : Z) (n : ℕ) : ∃ q, (K.chart p).inside q z n := by
  obtain ⟨x,hx⟩ := K.onto z
  let q : Cone p := ⟨p,mem_Iic.mpr le_rfl⟩
  have mem : z ∈ (K.chart p).possible q :=
    ⟨x,(congrArg K.view (pull_id q.property x)).trans hx⟩
  obtain ⟨r,_,h⟩ := (K.chart p).locate q z mem n
  exact ⟨r,h⟩

theorem restricts : CanRestrict K.schedule (K.chart p) := by
  intro J h
  obtain ⟨q,l,sub⟩ := p.restrict_range (K.lift_tri h) K.count
    (fun i hi x => K.outside _ _ i hi)
  refine ⟨⟨q,l⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := sub (mem_range_self x)
  exact ⟨K.view y, (K.view_put y (J (K.view y))).symm.trans (congrArg K.view hy)⟩

def single (f : X → X) (x : A Λ) : A Λ := Function.update x ⊥ (f (x ⊥))

theorem single_tri {f : X → X} (c : Continuous f) (inj : Function.Injective f) :
    Tri (single (Λ := Λ) f) where
  cont := by
    refine continuous_pi fun i => ?_
    by_cases e : i = ⊥
    · subst i
      simp only [single,Function.update_self]
      exact c.comp (continuous_apply _)
    simp only [single,Function.update_of_ne e]
    exact continuous_apply _
  atCut := by
    intro x y i
    constructor
    · intro h j l
      by_cases e : j = ⊥
      · subst j
        exact inj (by simpa only [single,Function.update_self] using h ⊥ bot_le)
      simpa only [single,Function.update_of_ne e] using h _ l
    intro h j l
    by_cases e : j = ⊥
    · subst j
      simp only [single,Function.update_self,h _ l]
    simp only [single,Function.update_of_ne e,h _ l]

theorem first_sacks : Trace.FirstSacks (K.chart p) := by
  intro q
  let f (x : X) := (K.addr p q (fun _ => x)).1
  have cont : Continuous f := (K.addr_cont p q).fst.comp (continuous_pi fun _ => continuous_id)
  have inj : Function.Injective f := fun _ _ e => (K.first_dep p q).mp e
  obtain ⟨T,perfect,ne,hT⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (isCompact_range cont).isClosed (Sacks.large Subset.rfl inj)
  refine ⟨⟨T,perfect,ne⟩,fun S l => ?_⟩
  have big : ¬ (f ⁻¹' S.val).Countable := by
    intro small
    exact Sacks.uncountable S ((small.image f).mono (by
      intro x hx
      obtain ⟨y,hy⟩ := hT (l hx)
      exact ⟨y,show f y ∈ S.val by rwa [hy],hy⟩))
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨g,sub,c,hg⟩ := (S.property.1.isClosed.preimage cont).exists_nat_bool_injection_of_not_countable big
  obtain ⟨r,hr,inc⟩ := q.val.restrict_range (single_tri c hg) (countable_singleton (⊥ : Λ))
    (fun i hi x => Function.update_of_ne (mt mem_singleton_iff.mpr hi) _ _)
  refine ⟨⟨r,hr.trans q.property⟩,hr,?_⟩
  rintro z ⟨x,hx⟩
  obtain ⟨y,hy⟩ := inc (mem_range_self x)
  have he : (K.addr p q (pull hr x)).1 = f (g (y ⊥)) :=
    (K.first_dep p q).mpr (by rw [← hy]; exact Function.update_self _ _ _)
  have h' : K.addr p q (pull hr x) = z :=
    (congrArg K.view (pull_comp hr q.property x).symm).trans hx
  rw [← h',he]
  exact sub (mem_range_self _)

end Coordinates

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
