import Formalizations.CHBracket.ArrayProduct

/-!
# Nodes and restrictions of the reading tree

Haoxuan Ye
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
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

theorem ordinal : S.IsOrdinal w := v₀.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))

theorem active (e : Rd_entry_d n i K) : g₀.Active i := (coords π.z v₀.schedule.1 e).2

theorem point (e : Node_d (S := S) T n x q) :
    S.mem n w ∧ S.MemberSubset x n ∧ S.mem q τ.Q := by
  obtain ⟨F,a,b⟩ := e
  obtain ⟨X,pw,h⟩ := v₀.sync a
  exact ⟨v₀.depth a,(pw _).mp (site h b),live h b⟩

theorem condition (e : Node_d (S := S) T n x q) : π.Has q := τ.has (v₀.point e).2.2

theorem node (hn : S.mem n w) (u : S.MemberSubset x n) : ∃ q, Node_d (S := S) T n x q := by
  obtain ⟨F,a⟩ := v₀.get hn
  obtain ⟨X,pw,h⟩ := v₀.sync a
  obtain ⟨q,b⟩ := below h ((pw _).mpr u)
  exact ⟨q,F,a,b⟩

theorem value (c : Node_d (S := S) T n x q) (e : LevelAt_d (S := S) T n F) :
    Rd_entry_d x q F := by
  obtain ⟨G,g,u⟩ := c
  obtain rfl := v₀.unique g e
  exact u

theorem only (c : Node_d (S := S) T n x q) (b : Node_d (S := S) T n x r) : q = r := by
  obtain ⟨F,a,e⟩ := c
  obtain ⟨_,_,h⟩ := v₀.sync a
  exact fixed π.z h.1 e (v₀.value b a)

theorem aligned (a : Node_d (S := S) T n x q) (b : Node_d (S := S) T n y r)
    (ik : S.mem i π.k) (e : Agree_d (S := S) K i x y) (c : π.Cut i q s) : π.Cut i r s := by
  obtain ⟨F,f,t⟩ := a
  obtain ⟨_,_,h⟩ := v₀.sync f
  exact shared h ik t (v₀.value b f) e c

theorem side (a : Node_d (S := S) T n x q) (b : Node_d (S := S) T m y r)
    (nm : S.mem n m) (t : Trunc_d (S := S) n y x)
    (e : Rd_entry_d n i K) (f : g₀.Fork i q u v) :
    (S.mem n y → π.Le r v) ∧ (¬ S.mem n y → π.Le r u) := by
  obtain ⟨F,h,l⟩ := a
  obtain ⟨G,g,k⟩ := b
  obtain ⟨_,_,s⟩ := v₀.sync h
  obtain ⟨z,⟨_,_,_,_,t',j,f',c⟩,b'⟩ := v₀.offspring h g nm e _ _ k
  obtain rfl := prefix_unique π.z t t'
  obtain rfl := fixed π.z s.1 l j
  obtain ⟨rfl,rfl⟩ := g₀.fork_unique (v₀.active e) f f'
  exact ⟨fun m => c.1 m ▸ b',fun m => c.2 m ▸ b'⟩

theorem lower (a : Node_d (S := S) T n x q) (b : Node_d (S := S) T m y r)
    (nm : n = m ∨ S.mem n m) (t : Trunc_d (S := S) n y x) : π.Le r q := by
  rcases nm with rfl|nm
  · obtain rfl := prefix_unique π.z t (trunc_id (v₀.point b).2.1)
    obtain rfl := v₀.only a b
    exact π.refl (v₀.condition a)
  obtain ⟨i,_,e⟩ := v₀.schedule.1.2.1 _ (v₀.point a).1
  obtain ⟨F,h,l⟩ := a
  obtain ⟨G,g,k⟩ := b
  obtain ⟨_,_,s⟩ := v₀.sync h
  obtain ⟨_,_,d⟩ := v₀.sync g
  exact descends v₀.schedule s d
    ⟨fun _ _ b' => b',i,e,v₀.offspring h g nm e⟩ k l t

theorem reads (a : Node_d (S := S) T n x q) (b : Node_d (S := S) T n y r)
    (u : Differ_d (S := S) K τ.α x y) : ∃ c, Paint_d (S := S) H q r c := by
  obtain ⟨_,h,l⟩ := a
  exact v₀.ready h _ _ _ _ l (v₀.value b h) u

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
