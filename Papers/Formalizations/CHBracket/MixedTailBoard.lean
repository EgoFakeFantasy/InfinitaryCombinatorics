import Formalizations.CHBracket.MixedTailFusion
import Formalizations.CHBracket.TailGraded

/-!
# Graded states in the extension and their finite ground workloads

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open ReadingRows Axiomatization
variable {g₀ : t.GradingData} {i₀ m₀ n₀ r₀ p₀ q₀ F₀ C₀ : M.Domain}
variable {F C Z n j' i' p' q' : A.N.Domain}

theorem counted (h : t.Coded g₀) : t.successorOrder.Counted (A.e A.P.ω) := by
  intro p hp
  obtain ⟨q,l,rfl⟩ := (A.map.full t.T.first.B _).mp hp
  obtain ⟨f,u,v⟩ := (t.fusing h).support₁ _ l
  refine ⟨A.e f,fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l A.map.zfc))
    (image_function_l A.e A.map.inj A.map.full (fn0_function_l A.ground_kp u)),?_⟩
  intro i ik c'
  obtain ⟨j,m,rfl⟩ := (A.map.full t.T.first.k _).mp ik
  obtain ⟨n,a,e⟩ := v j m (A.change_iff.mpr c')
  exact ⟨_,A.mem_iff.mpr a,A.entry_iff.mp e⟩

theorem graded_states (h : t.Coded g₀) (m : A.N.mem B P.Q) :
    ∃ Q R H, P.system.Board g₀.actual B Q R H ∧ Pool.Graded (pairing A.map.zfc) (A.e A.P.ω) Q R := by
  obtain ⟨Q,R,H,v⟩ := P.system.board A.map.nat m (counted h) (t.intervals h).2
  exact ⟨Q,R,H,v,v.graded (P.quotient_fusion h)⟩

variable {Q R : A.N.Domain}

theorem state_budget (v : P.system.Board g₀.actual B Q R H)
    (m : A.N.mem p Q) (a : A.N.mem n (A.e A.P.ω)) :
    ∃ r D, P.L.Tail t.G r ∧ Rd_entry_d p (A.e r) H ∧ g₀.first.Budget D ∧
      g₀.first.BackOf A.length D ∧ ∀ s, P.L.Tail t.G s → g₀.first.Save D r s →
        ∃ q, A.N.mem q Q ∧ Pool.Triple_d (S := A.N) R n q p ∧ Rd_entry_d q (A.e s) H := by
  obtain ⟨x,C,e,u,d',l⟩ := v.extend m a
  obtain ⟨r,hr,rfl⟩ := (P.tail _).mp (v.map.output_mem_of_pairMember e)
  obtain ⟨D,y,rfl⟩ := pull_budget (g₀ := g₀) u
  exact ⟨r,D,hr,e,y,pull_back (g₀ := g₀) d',
    fun _ t₀ h₀ => l _ (P.tail.read.mpr t₀) (A.save_iff.mp h₀)⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
