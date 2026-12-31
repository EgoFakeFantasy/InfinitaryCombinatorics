import RandomPlan
import RandomReadback

/-! Transferring decided digits through an active quotient. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
/- Avoidance on [n,k). The right endpoint w gives the whole tail. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Window_d / window_m (E J x n k l H q) in M using I :=
  ⟪∀ j ∈ l, ∀ i ∈ k, i ∉ n → entry_sat_l(i,j,J) →
    ∀ v, Bounding.mark_sat_l(H,i,v,q) → ¬ lit_sat_l(E,i,v,x)⟫

/-- A checked trial in a possibly new sequence. -/
def Trial (M : Structure.{u}) {L : Structure.{u}} (e : M.Domain → L.Domain) (F : L.Domain)
    (n p H l : M.Domain) : Prop :=
  ∃ z, RandomTree.Tag_d M z p H l ∧ Entry_d L (e n) (e z) F

variable {Ω : M.Domain → Prop}

theoremₛ first_window (hw : M.IsOmega w) (hk : M.mem k w)
    (gen : Generic_d M B R B Ω) (gm : Ω m) (dec : Decisions_d M w B R K)
    (safe : ∀ r, Ω r → Shield_d pairs w E J x n l K r)
    {L : Structure.{u}} (z : L.Models ZFC) (e : M.Domain → L.Domain)
    (inj : Function.Injective e) (all : ∀ a y, L.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    {G g : L.Domain} (filter : ∀ y, L.mem y G ↔ ∃ s, Ω s ∧ e s = y)
    (read : Reads_d L G g (e K))
    (initial : Initial_d L (e H) g (e k) (e q))
    (table : Decisions_d M w D V H) (qd : M.mem q D) :
    Window_d pairs E J x n k l H q := by
  intro j hj i hi notin ij v hit
  have iw := (hw.isOrdinal kp).transitive k hk i hi
  obtain_dep ⟨s,gs,u,_,markS⟩ := generic_digit Z dec gen gm iw
  have known := read _ ((filter _).mpr ⟨s,gs,rfl⟩) _ _ (Bounding.mark_image e all markS)
  have markQ := initial _ ((image_member_l e inj all).mpr hi) _ known
  obtain_dep ⟨a,c,ac,ea,ec⟩ := Bounding.mark_pull Z z e inj all markQ
  have ai := inj ea
  have cu := inj ec
  subst a c
  have vu := table.2.2.2 q qd i v u hit ac
  subst v
  exact safe s gs j hj i iw notin ij u markS

local_alias "later" => extension_l M zf B R B Ω

theoremₛ read_pledge (row : Row_stage_d M α B R b)
    (data : Context_d M a w B D V H p l i Y)
    (plan : Pledge_d (M := M) aPlan (Definable.nilEnv b) b B R m a K t)
    (gen : Generic_d M B R B Ω) (gm : Ω m)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    {F : (later).Domain} (tf : Qval_d M B R B Ω t F) :
    ∃ G g, (∀ y, y ∈ G ↔ ∃ x, Ω x ∧ e x = y) ∧
      Batch_d (pairing ez) (e w) (e B) (e D) (e V) (e H) (e p) (e l) (e i) (e Y) G g F ∧
      Reads_d (later) G g (e K) := by
  obtain_dep ⟨_,u,g,v,ca,gn,ck,forced⟩ := plan
  obtain_dep ⟨G,gv⟩ := name_value_l (R := R) (z := B) (U := Ω) gn.1
  let ρ := (((Definable.nilEnv b).push u).push g).push v
  let η := (((Definable.nilEnv G).push (e a)).push G).push (e K)
  have law : Forces_d M B R B aPlan.code.erase (ρ.push t) m :=
    (forces_env_l Z.1 _ aPlan.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))
      m).mp forced
  have sat := read_at Z row aPlan law gen gm η
    (Fin.cases (chk K v ck) (Fin.cases gv (Fin.cases (chk a u ca) (fun j => Fin.elim0 j)))) tf
  obtain_dep ⟨f,batch,read⟩ := (plan_iff ez η (image_context e all data) F).mp sat
  exact ⟨G,f,gname_value_l zf row.order gen gn gv e chk,batch,read⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
