import MixedCohen
import BookkeepingPrefix
import MixedLaw

/-! Use the library's internal stage relation to select a sequence, and capture one arbitrary new real on every late prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate MatchStage_d / matchStage_m (w N F C T g j x) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(x,w,w) ∧
    ∀ i, entry_sat_l(j,i,g) → ∀ y, Formula.satisfies_isFunctionFromTo_iff(y,w,w) →
      atStage_sat_l(N,F,C,T,y,i) → Stem.matches_sat_l(w,x,y)⟫

/-- Choice takes place in the terminal extension. Merely choosing
witnesses externally, one at a time, would not give an LCU family. -/
theoremₛ stage_tail
    (fresh : ∀ j, M.mem j μ → ∃ x, MatchStage_d pairs w N F C T g j x)
    (cover : ∀ y, func y w w → ∃ a, M.mem a μ ∧
      ∀ j, M.mem j μ → M.mem a j → ∃ i, ent j i g ∧ AtStage_d M N F C T y i) :
    Prediction.Tail pairs (WidthCoding.functions pairs w (fun x y => ¬ Stem.Matches_d M w x y)) μ := by
  let ρ := ((((((Definable.nilEnv w).push w).push N).push F).push C).push T).push g
  let φ : BinarySchema 6 := {
    code := closedₛ matchStage_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j x : φ.denote ρ j x ↔ MatchStage_d pairs w N F C T g j x :=
    readₛ matchStage_sat_l pairs Z.1 ((ρ.push j).push x)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,f,fn,ok⟩ := ZFC.collect_choice_l pairs Z φ ρ μ (by
    intro j hj
    obtain_dep ⟨x,good⟩ := fresh j hj
    exact ⟨x,(rel j x).mpr good⟩)
  refine ⟨f,⟨X,fn⟩,fun j x jx => ((rel j x).mp (ok j x jx)).1,?_⟩
  intro y fy
  obtain_dep ⟨a,ha,late⟩ := cover y fy
  refine ⟨a,ha,?_⟩
  intro j hj aj x jx bad
  obtain_dep ⟨i,ji,seen⟩ := late j hj aj
  exact bad (((rel j x).mp (ok j x jx)).2 i ji y fy seen)

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
include hd hv gen chk full

theoremₛ Frame.late {y : (large).Domain} (sub : (large).MemberSubset y (e N)) :
    ∃ i, M.mem i π ∧ ∀ k, M.mem k π → M.mem i k →
      ∀ B', ent k B' F → ∃ r, Name_d M B' r ∧ Qval_d M D V D Ω r y := by
  obtain_dep ⟨U,_,dense,_⟩ := Frame.density Z row hd hv
  have st := row.sys.stages _ _ _ hd hv
  have hw := row.scale.hw
  have cc := row.cc _ _ _ hd hv
  have sw := reflexive_size Z w
  obtain_dep ⟨r,nice,vr⟩ := onto_in Z st.order gen e chk full hw st.base
    ⟨ZF.omega_cardinal_l pairs zf hw,sw⟩ cc (ZF.countable_product_l pairs zf hw sw sw row.box)
    dense sub
  obtain_dep ⟨i,hi,tail⟩ := localize Z hw row.sys row.fs row.len.2.1 row.scale.target.2 hd hv
    (enlarge Z (fun p hp => (dense.1 p hp).1) nice)
  refine ⟨i,hi,?_⟩
  intro k hk ik B' hb
  obtain_dep ⟨_,R',_,hr⟩ := prefix_rows Z row.sys hd hk
  exact ⟨r,simple_name Z (row.sys.stages _ _ _ hb hr).base (tail k hk ik B' hb),vr⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
