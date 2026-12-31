import Formalizations.UniversalNull.GuardWindow
import Formalizations.UniversalNull.HighExtension

/-! The same second uncountable cardinal is the least size of a positive
set and the least size of a family breaking universal nullity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable (V : StandardWorld.{u})

theorem StandardWorld.second_minimum
    (h : V.model.SatisfiesSentence guardWindow) {κ δ b n}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (two : V.model.IsHartogsNumber V.pairing δ κ)
    (k : CantorMass.Non_d V.pairing V.w V.P n)
    (l : V.model.MemberSubset δ b) (u : V.model.MemberSubset b n) :
    b = δ ∧ n = δ := by
  obtain ⟨X,le,p⟩ := V.guard_bound h one two
  have nd : V.model.MemberSubset n δ := by
    rcases KP.ordinal_trichotomy_l V.kp k.1.1 two.1 with e|d|d
    · exact e ▸ fun _ a => a
    · exact two.1.transitive.memberSubset d
    exact (k.2.2 _ d X le p).elim
  exact ⟨V.extensional.eq_of_same_members _ _ fun i => ⟨fun m => nd i (u i m),l i⟩,
    V.extensional.eq_of_same_members _ _ fun i => ⟨nd i,fun m => u i (l i m)⟩⟩

theorem second_extension (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η c, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
        V.model.mem κ δ ∧ V.model.MemberSubset η c ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := by
  obtain ⟨G,U,V,g,s,e,w,z,_,eq,κ,δ,η,a,b,n,c,o,t,d,lo,hi,k,hc,cov,_,l,j,v,r,m,f⟩ :=
    high_extension
  have y := G.satisfies g (set_guard_window ch)
  rw [← e] at y
  obtain ⟨rfl,rfl⟩ := V.second_minimum y o t k j v
  have u := m ch
  subst a
  exact ⟨G,U,V,g,s,e,w,z,eq,_,_,_,c,o,t,d,lo,hi,k,hc,cov,l,r,f⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
