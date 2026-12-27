import Formalizations.CHBracket.FusionPlan

/-!
# Fusion preserves a common set of coordinates

For fixed input all cluster points of the finite-stage outputs
lie in the limiting graph. Coordinatewise convergence keeps both
the output dependence and the addresses used to read payments.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

variable {Γ : Type} [LinearOrder Γ] {E : Γ → Type} [∀ i, Inhabited (E i)]

structure Restriction (E : Γ → Type) [∀ i, Inhabited (E i)] where
  support : Set Γ
  accepts : ∀ i, E i → Prop
  unused : ∀ i, accepts i default

structure Restriction.Holds (R : Restriction E) (p : Full E) : Prop where
  subset : p.supp ⊆ R.support
  outputs : ∀ x y, EqOn x y R.support → EqOn (p.f x) (p.f y) R.support
  payments : ∀ x y, EqOn x y R.support → ∀ i ν, p.pay i ν x = p.pay i ν y
  values : ∀ i ν x, R.accepts i (p.pay i ν x)

theorem Restriction.Holds.inverse {R : Restriction E} {p : Full E} (h : R.Holds p)
    {x y : A Γ} (e : EqOn (p.f x) (p.f y) R.support) : EqOn x y R.support := by
  let z : A Γ := fun i => if i ∈ R.support then x i else y i
  have a : EqOn x z R.support := fun _ l => (ite_eq_left l).symm
  have t : z = y := by
    apply p.chart.inj
    funext i
    by_cases u : i ∈ R.support
    · exact (h.outputs _ _ a u).symm.trans (e u)
    have v : i ∉ p.supp := fun b => u (h.subset b)
    rw [p.fixed _ v,p.fixed _ v]
    exact ite_eq_right u
  exact t ▸ a

namespace Sequence

variable {ι : Type} [LinearOrder ι] [Nonempty ι] [WellFoundedLT Γ] (s : Sequence ι E)

theorem convergence (x : A Γ) : Tendsto (fun j => (s.a j).f x) atTop (𝓝 (s.limit x)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro y hy
  have t : (x,y) ∈ s.limitSet := by
    intro p g h
    by_contra bad
    have avoid : ∀ᶠ z in 𝓝 y, (x,z) ∉ Band p g :=
      (show Continuous fun z => (x,z) from continuous_const.prodMk continuous_id).continuousAt
        ((band_closed _ _).isOpen_compl.mem_nhds bad)
    obtain ⟨j,out,u⟩ := ((hy.frequently avoid).and_eventually h).exists
    exact out ⟨Plan.pull u.sub x,Plan.apply_pull _ _,u.agree x⟩
  exact funext fun i => preserve t (s.mem x) (i := i) (fun _ _ => rfl) i le_rfl

variable {R : Restriction E}

theorem output_on (h : ∀ j, R.Holds (s.a j)) {x y : A Γ} (e : EqOn x y R.support) :
    EqOn (s.limit x) (s.limit y) R.support := by
  intro i hi
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp (s.convergence x) i)
    (tendsto_pi_nhds.mp (s.convergence y) i)
    (Eventually.of_forall fun j => (h j).outputs x y e hi)

theorem preserves_support [Countable ι] (h : ∀ j, R.Holds (s.a j)) :
    R.Holds s.fusion where
  subset := iUnion_subset fun j => (h j).subset
  outputs _ _ e := s.output_on h e
  payments x y e i ν := by
    change s.payment i ν x = s.payment i ν y
    unfold payment
    split
    · rename_i a
      refine (h a.choose).payments _ _ ((h a.choose).inverse ?_) _ _
      rw [s.addr_eq,s.addr_eq]
      exact s.output_on h e
    rfl
  values i ν x := by
    change R.accepts i (s.payment i ν x)
    unfold payment
    split
    · exact (h _).values _ _ _
    exact R.unused _

end Sequence

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
