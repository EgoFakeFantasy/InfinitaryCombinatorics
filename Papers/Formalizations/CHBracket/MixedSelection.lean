import Formalizations.CHBracket.MixedFocus
import Formalizations.CHBracket.MixedRegisters

/-!
# Finite fronts from the test tree in an arbitrary mixed extension

Use the actual budget at a preliminary state. The resulting
terminal pattern lives in the ground model and all of its surviving
moves stay on the restricted board.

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
open Cuts.Reading Cuts.Packing
variable {Q R O G h a' b' : A.N.Domain} {K L N E I D T : M.Domain}
variable {C₁ A₀ U₀ V₀ B₀ T₀ a₀ b₀ j₀ t₀ v₀ : M.Domain}
variable {r' s' t' v' x' y' : A.N.Domain}
open Cuts.Arrays Cuts.Arrays.Selection Cuts.Arrays.Testing
variable {Y' Z' Q' h' : A.N.Domain}

theorem focus_displays (e : P.Complete H) (o : P.Covered g₀ K L H B a' b' Z O F G)
    (v : P.system.Board g₀.actual B Q R h) (f : P.Focused Z O Q R h Q' h')
    (ha : A.N.mem a' V) (hb : A.N.mem b' V)
    (j : Independent.Join_d (S := A.N) P.B P.V H V U) : P.Displays K Q' R h' Z O F G U := by
  intro x hx n hn Y y
  obtain ⟨p,D,u,k,l,m,w⟩ := P.state_budget v (f.sub _ hx) hn
  have pre := f.preliminary _ _ ((f.read _ _).mpr ⟨hx,k⟩)
  obtain ⟨r,hr,meets⟩ := o.request P.sq e.2.2.1 j ha hb y pre
    (P.tail.read.mpr u) (checked_budget (g₀ := g₀) l) (checked_back (g₀ := g₀) m)
  obtain ⟨b,N,E,I,D',W,t',h',a,c',T,l',w',z,s⟩ :=
    P.terminal_pattern (g₀ := g₀) (K := K) meets
  refine ⟨r,hr,b,N,E,I,D',W,t',h',a,c',T,l',w',z,?_⟩
  intro q hq j'
  obtain ⟨p',hp',k',m'⟩ := w q hq (s q hq j')
  have b' := f.down _ hx _ hp' ⟨n,hn,k'⟩
  exact ⟨p',b',k',(f.read _ _).mpr ⟨b',m'⟩⟩

theorem selection_fronts (u : t.Coded g₀) (e : P.Complete H)
    (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)) :
    P.HasFronts H K L := by
  obtain ⟨a,b,ha,hb,B,Z,O,F,G,o⟩ := P.registers u e base
  obtain ⟨Q,R,h,Q',h',v,f⟩ := P.focus u o.root Z O
  have xk := (A.second.2 _ A.map.first.1).mpr
    (ZF.exists_inclusionInjection (ZFC.models_zf_l A.map.zfc) (pairing A.map.zfc) (fun _ l => l))
  refine ⟨a,b,ha,hb,Z,O,F,G,Q',R,h',?_,o.small,P.focus_states o v f,?_⟩
  · intro z hz
    obtain ⟨r,hr,t⟩ := o.basic _ hz
    exact ⟨r,A.second.1.transitive _ xk _ hr,t⟩
  intro V U m j
  exact P.focus_displays e o v f ((m _).mpr (.inl rfl)) ((m _).mpr (.inr rfl)) j

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
