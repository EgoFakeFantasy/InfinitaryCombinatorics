import Formalizations.CHBracket.TailBoard
import Formalizations.CHBracket.PoolFusion
import Formalizations.CHBracket.TailRefine

/-!
# Basic operations on the graded state space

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

namespace TailSystem
variable (τ : TailSystem π)
variable {A₀ B₀ C₀ T₀ E₀ R₀ O₀ Y₂ H₃ m₀ k₀ x₁ y₁ : S.Domain}

namespace Board
variable {τ : TailSystem π} {Q h : S.Domain} (v₀ : τ.Board g₀ b Q R h)
include v₀

theorem unpack (m : S.mem x Q) : ∃ p A, KPair_d S x p A ∧ τ.Position g₀ b p A :=
  (v₀.states _).mp m

theorem position (m : S.mem x Q) (e : KPair_d S x p A) : τ.Position g₀ b p A := by
  obtain ⟨q,C,u,t⟩ := v₀.unpack m
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ e u
  exact t

theorem pair (u : τ.Position g₀ b p A) : ∃ x, S.mem x Q ∧ KPair_d S x p A := by
  obtain ⟨x,e⟩ := (pairing π.z).total p A
  exact ⟨x,(v₀.states _).mpr ⟨p,A,e,u⟩,e⟩

theorem entry (e : KPair_d S x p A) (m : S.mem x Q) : Rd_entry_d x p h :=
  (v₀.read _ _).mpr ⟨m,_,e⟩

theorem start (m : S.mem p τ.Q) (d : τ.Le p b) : ∃ x, S.mem x Q ∧ Rd_entry_d x p h := by
  obtain ⟨U,u⟩ := π.book v₀.counted
  obtain ⟨A,a,c⟩ := τ.schedule v₀.hw u g₀ (τ.has m)
  obtain ⟨x,e,j⟩ := v₀.pair ⟨m,d,a,c⟩
  exact ⟨x,e,v₀.entry j e⟩

theorem triple (hn : S.mem n w) (mx : S.mem x Q) (my' : S.mem y Q)
    (e : KPair_d S x p A) (f : KPair_d S y q C) :
    Pool.Triple_d (S := S) R n y x ↔ τ.Refines g₀ n p A q C := by
  refine (v₀.order _ _ _).trans ⟨fun m => m.2.2.2 _ _ _ _ e f,fun u => ⟨hn,my',mx,?_⟩⟩
  intro _ _ _ _ e' f'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ e e'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ f f'
  exact u

theorem refl (hn : S.mem n w) (m : S.mem x Q) : Pool.Triple_d (S := S) R n x x := by
  obtain ⟨_,_,e,hp,_⟩ := v₀.unpack m
  exact (v₀.triple hn m m e e).mpr (τ.refine_refl hp hn g₀ _)

theorem trans (d : Pool.Triple_d (S := S) R n y x) (t : Pool.Triple_d (S := S) R n z y) :
    Pool.Triple_d (S := S) R n z x := by
  obtain ⟨hn,my',mx,_⟩ := (v₀.order _ _ _).mp d
  have mz := ((v₀.order _ _ _).mp t).2.1
  obtain ⟨_,_,e,hp,_,s,_⟩ := v₀.unpack mx
  obtain ⟨_,_,f,_⟩ := v₀.unpack my'
  obtain ⟨_,_,g,_⟩ := v₀.unpack mz
  exact (v₀.triple hn mx mz e g).mpr (τ.refine_trans v₀.iv hp hn s
    ((v₀.triple hn mx my' e f).mp d) ((v₀.triple hn my' mz f g).mp t))

theorem lower (mn : S.mem m n) (d : Pool.Triple_d (S := S) R n y x) :
    Pool.Triple_d (S := S) R m y x := by
  obtain ⟨hn,my',mx,_⟩ := (v₀.order _ _ _).mp d
  have hm := (v₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))).transitive _ hn _ mn
  obtain ⟨_,_,e,_,_,s,_⟩ := v₀.unpack mx
  obtain ⟨_,_,f,_⟩ := v₀.unpack my'
  exact (v₀.triple hm mx my' e f).mpr (τ.refine_lower v₀.hw hn mn s
    ((v₀.triple hn mx my' e f).mp d))

theorem mono (e : Rd_entry_d x p h) (f : Rd_entry_d y q h) (l : Pool.Le_d (S := S) w R y x) :
    ConeAt_d (S := S) τ.Q π.R p q := by
  obtain ⟨_,_,d⟩ := l
  obtain ⟨_,_,_,t⟩ := (v₀.order _ _ _).mp d
  obtain ⟨_,_,u⟩ := (v₀.read _ _).mp e
  obtain ⟨_,_,v⟩ := (v₀.read _ _).mp f
  exact τ.refines (v₀.map.output_mem_of_pairMember e) (v₀.map.output_mem_of_pairMember f)
    (t _ _ _ _ u v).1

end Board
end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
