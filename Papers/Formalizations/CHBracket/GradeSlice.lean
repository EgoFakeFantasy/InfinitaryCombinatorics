import Formalizations.CHBracket.GradeTables
import Formalizations.CHBracket.FactorWeaken

/-!
# Interpreting a marked stage of the numbered history

Representatives in the successor row are interchangeable for the
preservation test. The canonical split is recorded by existence of
three representatives with one literal prefix.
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

structure Grading (π : Filtration S) (P : Run S π.k) (F E M N : S.Domain) where
  D : S.Domain
  V : S.Domain
  last : P.Row π.k D V
  code : Presentation (pairing P.z) π.k D V P.F π.B π.R π.L F
  chosen : Marked (pairing P.z) π.k E
  splits : BoxTable (S := S) π.k M (RawDuo_d (pairing P.z) P.F P.G F)
  grades : BoxTable (S := S) π.k N (RawGuard_d (pairing P.z) P.F P.G F P.b)

variable {π : Filtration S} {P : Run S π.k}

namespace Grading
variable {Δ : Grading π P F E M N}
abbrev IsSplit (M i p q r : S.Domain) := Cell_d (S := S) M i p q r
abbrev Preserves (N i m p q : S.Domain) := Cell_d (S := S) N i m p q
structure Slice (Δ : Grading π P F E M N) (i j : S.Domain) where
  B : S.Domain
  R : S.Domain
  X : S.Domain
  Y : S.Domain
  before : P.Row i B R
  after : P.Row j X Y
  jk : S.mem j π.k
  succ : S.SuccessorOf j i
  tr : Transition S i B R X Y
  sacks : tr.SacksFiber
  base : tr.b = P.b
  raw : Layer_d (pairing P.z) P.F P.G i j B R X Y tr.t

theorem slice (A : Grading π P F E M N) (count : CountableModels.SetForcing.Enumerated S)
    (ei : S.mem i E) (jk : S.mem j π.k) (succ : S.SuccessorOf j i) :
    Nonempty (Slice A i j) := by
  obtain ⟨ik,g,t⟩ := (A.chosen _).mp ei
  obtain ⟨B,R,b₀⟩ := P.initial A.last ik
  obtain ⟨X,Y,d⟩ := P.initial A.last jk
  obtain ⟨J₀,s,h,a⟩ := layer count b₀ d succ (P.sacks t succ b₀ d)
  exact ⟨⟨B,R,X,Y,b₀,d,jk,succ,J₀,s,h,a⟩⟩

namespace Slice
variable (l₀ : Slice Δ i j)
include l₀

theorem ik : S.mem i π.k := π.ord.transitive _ l₀.jk _ l₀.succ.predecessor_mem

theorem ne : j ≠ π.k := fun e =>
  KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (e ▸ l₀.jk)

theorem here (h : S.mem p' l₀.X) (v : Entry_d S p' p F) : π.Level j p :=
  ⟨(Δ.code.bounds v).2,.inr (P.on_level Δ.code l₀.jk l₀.after h v)⟩

theorem choose (h : π.Level j p) : ∃ p', S.mem p' l₀.X ∧ Entry_d S p' p F :=
  P.from_level Δ.code l₀.after (h.2.resolve_left l₀.ne)

theorem read_order (hp : S.mem p' l₀.X) (hq : S.mem q' l₀.X)
    (u : Entry_d S p' p F) (v : Entry_d S q' q F) :
    π.Le p q ↔ Entry_d S p' q' l₀.Y :=
  (Δ.code.read_order (P.stable Δ.last).1.order u v).trans
    ((final_link l₀.after Δ.last).order _ _ hp hq)

theorem name (hp : S.mem p' l₀.X) : ∃ p, π.Level j p ∧ Entry_d S p' p F := by
  obtain ⟨p,_,c⟩ := Δ.code.fn.2.2 _ ((final_link l₀.after Δ.last).mem _ hp)
  exact ⟨p,l₀.here hp c,c⟩

theorem same (hp : S.mem p' l₀.X) (hq : S.mem q' l₀.X)
    (u : Entry_d S p' p F) (v : Entry_d S q' p F) : l₀.tr.Guard m p' q' := by
  have pp := π.refl (Δ.code.bounds u).2
  exact l₀.tr.guard_equiv l₀.sacks hp hq ((l₀.read_order hq hp v u).mp pp)
    ((l₀.read_order hp hq u v).mp pp)

end Slice
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
