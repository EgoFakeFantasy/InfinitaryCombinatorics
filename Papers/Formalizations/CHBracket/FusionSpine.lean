import Formalizations.CHBracket.FusionUnion
import Formalizations.CHBracket.FusionLaws

/-!
# The invariant for the recursion through all stages

Each row bounds the projected sequence. At a successor of a marked
coordinate the row must also retain all grades stable from each term.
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

namespace Grading
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

set_predicate LocalBound_d / localBoundRows_m (k w B R L E N G j a) in S :=
  ⟪∀ n ∈ w, ∀ p ∈ B, rd_entry0_sat_l(n,p,G) →
    ∃ x ∈ B, restrict_sat_l(k,B,R,L,j,p,x) ∧ rd_entry0_sat_l(a,x,R) ∧
      ∀ i ∈ E, nextIndex_sat_l(i,j) → ∀ m ∈ w, staysAt_sat_l(k,w,B,R,L,N,G,i,m,n,p) →
        cell_sat_l(N,i,m,x,a)⟫

set_predicate Point_d / pointRows_m (k w B R L E N G H F K j r) in S :=
  ⟪∃ X a, rd_entry0_sat_l(j,X,H) ∧ r ∈ X ∧ withinRows_sat_l(K,r) ∧
    rd_entry0_sat_l(r,a,F) ∧ LocalBound_d(k,w,B,R,L,E,N,G,j,a)⟫

structure Spine (Δ : Grading π P F E M N) (G K : S.Domain) : Prop where
  count : CountableModels.SetForcing.Enumerated S
  lim : S.IsLimitOrdinal π.k
  wk : S.mem P.ω π.k
  fn : S.IsSetFunctionFromTo (pairing P.z) G P.ω π.B
  stable : StableRows_d (S := S) π.k P.ω π.B π.R π.L E N G
  small : S.CardinalLessOrEqual (pairing P.z) K P.ω
  cov : ∀ n p, Rd_entry_d n p G → ∀ i, S.mem i π.k → π.Change p i → S.mem i K

namespace Spine
variable (H₁ : Spine Δ G K)

abbrev BoundAt (_h : Spine Δ G K) (j a) := LocalBound_d (S := S) π.k P.ω π.B π.R π.L E N G j a
abbrev At (_h : Spine Δ G K) (j r) := Point_d (S := S) π.k P.ω π.B π.R π.L E N G P.F F K j r

def grading : Grades π P.ω := ⟨E,M,N,Δ.gradeSystem H₁.count H₁.lim H₁.wk⟩

end Spine

variable (A₀ : Grading π P F E M N)
include A₀
theorem at_level (e : P.Row i B R) (hr : S.mem r B) (v : Entry_d S r a F) :
    π.Level i a := by
  rcases (P.next _).mp (P.index e) with ik|ik
  · exact ⟨(A₀.code.bounds v).2,.inr (P.on_level A₀.code ik e hr v)⟩
  exact ⟨(A₀.code.bounds v).2,.inl (P.z.1.eq_of_same_members _ _ ik)⟩

theorem read_order (e : P.Row i B R) (hr : S.mem r B) (ht : S.mem t B)
    (v : Entry_d S r a F) (w' : Entry_d S t b F) : π.Le a b ↔ Entry_d S r t R :=
  (A₀.code.read_order (P.stable A₀.last).1.order v w').trans
    ((final_link e A₀.last).order _ _ hr ht)

theorem name (e : P.Row i B R) (hr : S.mem r B) :
    ∃ a, π.Level i a ∧ Entry_d S r a F := by
  obtain ⟨a,_,v⟩ := A₀.code.fn.2.2 _ ((final_link e A₀.last).mem _ hr)
  exact ⟨a,A₀.at_level e hr v,v⟩

theorem cut_at (e : P.Row i B R) (hr : S.mem r B) (v : Entry_d S r a F)
    (u : Entry_d S t b F) (h : S.IsRestrictionOf I r t i) : π.Cut i b a := by
  rcases (P.next _).mp (P.index e) with ik|ik
  · have ne : i ≠ π.k := fun l =>
      KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (l ▸ ik)
    exact (π.proper_cut ne).mpr (P.cut_code A₀.last A₀.code ik e u hr v h)
  obtain rfl := P.z.1.eq_of_same_members _ _ ik
  have raw := (P.stable A₀.last).1.rows _ (A₀.code.bounds u).1
  obtain rfl := h.eq P.z.1 (self_restrict P.z raw)
  obtain rfl := A₀.code.fn.1.2 _ _ _ v u
  exact π.self (π.total (A₀.code.bounds v).2)

omit A₀
namespace Spine
variable (H₁ : Spine Δ G K)
include H₁

theorem marked (ei : S.mem i E) (sc : S.SuccessorOf j i)
    (px : π.Cut j p x) (qy : π.Cut j q y) :
    H₁.grading.KeepsAt i m p q ↔ H₁.grading.Keep i m x y :=
  H₁.grading.grade_iff (H₁.grading.rules ei sc).1 sc px qy

end Spine
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
