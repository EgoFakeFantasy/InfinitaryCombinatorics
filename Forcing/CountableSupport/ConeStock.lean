import HullTargets
import SubmatrixOpposite

/-! Read checked cones and pass to the full stocks of nice names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
variable (ψ : BinarySchema 1)

variable (hE : Extensional M) in
/-- All five parameters, including the ground index order, are checked. -/
set_predicate On_d / on_m (D V b c N L S E) in M using hE, ψ :=
  ⟪∃ a n l s r, check_sat_l(b,c,a) ∧ check_sat_l(b,N,n) ∧ check_sat_l(b,L,l) ∧
    check_sat_l(b,S,s) ∧ check_sat_l(b,E,r) ∧ ForcesCone_d(D,V,a,n,l,s,r)⟫

include Z in
theoremₛ read_on (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (onSet : On_d (M := M) ψ D V b c N L S E) : InAll Z ψ b D V c N L S E := by
  obtain_dep ⟨a,n,l,s,r,ca,cn,cl,cs,cr,force⟩ := onSet
  intro H gen K e chk full inj ez
  let ρ := (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l (Surface.sp_cons n
    (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
  let ξ := (⟨Surface.sp_cons (e E) (Surface.sp_cons (e S) (Surface.sp_cons (e L)
    (Surface.sp_cons (e N) (Surface.sp_cons (e c) Fin.elim0)))),fun _ => e D⟩ : Env K 5)
  have sat := (forcing_closed_truth_l (ZFC.models_zf_l Z) O gen
    (realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl) ρ ξ
    (Fin.cases (chk E r cr) (Fin.cases (chk S s cs) (Fin.cases (chk L l cl)
      (Fin.cases (chk N n cn) (Fin.cases (chk c a ca) (fun j => Fin.elim0 j))))))).mp
    ⟨b,at_top O hb top gen,force b hb (nz Z hb)⟩
  exact (realCone_sat_l (pairing ez) ψ ez.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mp sat

theoremₛ omega_size (hw : M.IsOmega w) : M.IsInfiniteCardinal pairs w w :=
  ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩

theoremₛ stock_cone (hw : M.IsOmega w)
    (O : order D V D) (cc : Ccc_d M pairs w D V D) (hb : M.mem b D)
    (top : ∀ p, M.mem p D → ent p b V) (sn : card N w) (sl : card L w)
    (pre : Preord_d M S E) (dir : Strong_d pairs w S E)
    (forced : On_d (M := M) ψ D V b c N L S E) :
    ∃ a P Q T, Check_d M b c a ∧ Pool_d pairs w b D N P ∧ Pool_d pairs w b D L Q ∧
      Test_d M ψ D V a P Q T ∧ Cones.COB_d pairs P Q T S E := by
  obtain_dep ⟨a,n,l,s,r,ca,cn,cl,cs,cr,force⟩ := forced
  obtain_dep ⟨P,p⟩ := pool Z hb w N
  obtain_dep ⟨Q,q⟩ := pool Z hb w L
  obtain_dep ⟨T,code⟩ := test Z ψ D V a P Q
  obtain_dep ⟨κ,nxt⟩ := ZF.exists_hartogsNumber zf pairs w
  have om := hw.isOrdinal kp
  have lt := (nxt.2 w om).mpr (reflexive_size Z w)
  have d : Cones.Directed_d pairs S E κ :=
    fun μ m A sub size => dir A sub (compose_size Z size ((nxt.2 μ (nxt.1.mem m)).mp m))
  have equiv := FirstOrderSemantics.sound_l Z (derives_equivalence ψ)
  rw [Structure.satisfiesSentence_iff] at equiv
  refine ⟨a,P,Q,T,ca,p,q,code,?_⟩
  exact ((equivalence_sat_l ψ (pairing Z) Z.1 (Definable.nilEnv w)).mp (equiv (fun _ => w))
    w w κ D V b N L c a P Q T S E n l s r hw (omega_size Z hw) O cc hb top sn sl
    nxt.1 lt pre d p q code ca cn cl cs cr).mpr force

end Submatrix
end InfinitaryCombinatorics.CountableSupport
