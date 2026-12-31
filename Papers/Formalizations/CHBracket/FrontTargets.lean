import Formalizations.CHBracket.FrontPullback
import Formalizations.CHBracket.PoolFaces
import Formalizations.CHBracket.FrontPattern

/-!
# The terminal test for an address

The choice of which leaves need a rectangle can be made in the extension.
Internal finiteness of the diagram returns that choice to the ground model.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
open Cuts.Reading

set_predicate Terminal_d / frontTerminal_m (X K Q R Z F G r U s) in S :=
  ⟪∃ v ∈ X, inOpen_sat_l(Q,R,Z,v,s) ∧
    (rectangle_sat_l(Q,R,Z,r,s,U) ∨ Last.opposite_sat_l(K,F,G,r,v))⟫

include Z in
theoremₛ terminal_marks (B J k X Q R V r Y : S.Domain) :
    ∃ W, ∀ x, S.mem x W ↔ S.mem x B ∧ Rd_entry_d x k J ∧
      ∀ s, Rd_entry_d x s X → Rectangle_d (S := S) Q R V r s Y := by
  obtainₛ W,w := ⟪x ∈ B | rd_entry0_sat_l(x,k,J) ∧
    ∀ s, rd_entry0_sat_l(x,s,X) → rectangle_sat_l(Q,R,V,r,s,Y)⟫
  exact ⟨W,w⟩

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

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
open Cuts.Reading Cuts.Packing
variable {Q R O G h a' b' : A.N.Domain} {K L N E I D T : M.Domain}
variable {C₁ A₀ U₀ V₀ B₀ T₀ a₀ b₀ j₀ t₀ v₀ : M.Domain}
variable {r' s' t' v' x' y' : A.N.Domain}

abbrev Terminal (K : M.Domain) (Z F G r U s : A.N.Domain) :=
  Terminal_d (S := A.N) (A.e A.P.X) (A.e K) P.Q (A.e t.T.first.R) Z F G r U s

theorem designate (l : t.C.Layout g₀.first a U₀ N E I D T)
    (Y : A.N.Domain)
    (good : ∀ s C, M.mem s t.T.first.B → Rd_entry_d s C U₀ → (∀ z, ¬ M.mem z C) →
      P.Terminal K Z F G r' Y (A.e s)) :
    ∃ W, t.C.Pattern a N E I D W ∧ P.Faces K N I D W Z F G r' ∧ P.Corners W D Z r' Y := by
  obtain ⟨W,w⟩ := terminal_marks A.map.zfc (A.e N) (A.e I) (A.e t.T.κ₁) (A.e D)
    P.Q (A.e t.T.first.R) Z r' Y
  obtain ⟨W₀,sub,rfl⟩ := A.pull_subfinite l.fin (Y := W) (fun _ m => ((w _).mp m).1)
  have chosen x (u : M.mem x W₀) := ((w _).mp (A.mem_iff.mpr u)).2
  have endAt x i (m : M.mem x W₀) (h : Rd_entry_d x i I) : i = t.T.κ₁ := by
    have v := A.entry_iff.mpr (chosen _ m).1
    obtain ⟨O,e⟩ := KP.exists_empty A.ground_kp
    have f := (l.pattern O (fun _ m => (e _ m).elim) (fun _ _ m => (e _ m).elim)).cuts
    exact (fn0_function_l A.ground_kp f).1.2 _ _ _ h v
  refine ⟨W₀,l.pattern W₀ sub endAt,?_,?_⟩
  · intro x s m i d'
    obtain ⟨C,u,v⟩ := l.terminal _ _ i d'
    obtain ⟨a,j,k',o⟩ := good _ _ (l.nodes.bound_l d').2 u v
    refine ⟨a,j,k',o.imp_left fun z => A.mem_iff.mp ((w _).mpr
      ⟨A.mem_iff.mpr m,A.entry_iff.mp i,?_⟩)⟩
    intro p o'
    have f : A.N.IsSetFunctionFromTo (pairing A.map.zfc) (A.e D) (A.e N) (A.e t.T.first.B) :=
      image_function_l A.e A.map.inj A.map.full (fn0_function_l A.ground_kp l.nodes)
    obtain rfl := f.1.2 _ _ _ o' (A.entry_iff.mp d')
    exact z
  exact fun _ _ m s => (chosen _ m).2 _ (A.entry_iff.mp s)

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
