import EscapeGain
import GuardrailAssembly
import GuardrailBooks

/-! A checked initial block is linearly unbounded in every later column of the same guardrail iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Escape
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
include Z in
theoremₛ next_index (o : ord δ) (ha : M.mem α δ) (hi : M.mem i α) :
    ∃ j, M.SuccessorOf j i ∧ M.mem j δ ∧ M.MemberSubset j α := by
  obtainₛ j,s := ⟪succₛ(i)⟫
  have oa := o.mem ha
  have sub : M.MemberSubset j α := by
    intro x hx
    rcases (s x).mp hx with xi | eq
    · exact oa.transitive i hi x xi
    exact (Z.1.eq_of_same_members x i eq).symm ▸ hi
  refine ⟨j,s,?_,sub⟩
  rcases KP.ordinal_trichotomy_l kp (KP.successor_isOrdinal kp (oa.mem hi) s) oa with eq | lt | gt
  · exact eq.symm ▸ ha
  · exact o.transitive α ha j lt
  exact (KP.mem_irrefl_d kp α (sub α gt)).elim

variable (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (sys : Row_system_d pairs δ F G b) (fs : Row_system_supp_d pairs false w F)
    (along : Along_d pairs w b t P E H T Q δ F G) (loaded : Loaded_d M δ b S F G)
    (hd : ent α D F) (hv : ent α V G) (sub : M.MemberSubset κ α)
    (cp : Check_d M b P u) (ck : Check_d M b K v)
    (first : ∀ i, M.mem i κ → Pick_d M S i u v t)
include hw fixed₀ sys fs along loaded hd hv sub cp ck first

theoremₛ axes (hi : M.mem i κ) : Axis pairs i b t P K D V := by
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  obtain_dep ⟨j,s,hj,ja⟩ := next_index Z sys.conditions.1 ha (sub i hi)
  obtain_dep ⟨C,hc⟩ := (sys.conditions.2.2 j).mp hj
  obtain_dep ⟨J,hj'⟩ := (sys.relations.2.2 j).mp hj
  obtain_dep ⟨B',R,hb,hr⟩ := prefix_rows Z sys hc s.predecessor_mem
  obtain ⟨named,next⟩ := loaded i j hj s B' R C J u v t hb hr hc hj' (first i hi)
  have ij := (sys.conditions.1.mem hj).transitive.memberSubset s.predecessor_mem
  obtain_dep ⟨h,hh⟩ := inhabited Z fixed₀.1
  obtain_dep ⟨_,_,_,cat,book,_,steps⟩ := along h hh
  obtain_dep ⟨_,_,_,tables⟩ := fixed₀.2.2.2.1
  have thin' := trials_thin Z hw fixed₀.2.2.1 tables cat book
  have seat := (maintain Z hw sys fs thin' steps (sys.conditions.1.transitive _ hj _ s.predecessor_mem) B' R hb hr).1
  constructor
  exact ⟨j,B',R,C,J,v,⟨s,sys.stages _ _ _ hb hr,sys.stages _ _ _ hc hj',
    sys.links _ _ _ _ _ _ hb hr hc hj' ij,seat,u,cp,named,next⟩,
    sys.links _ _ _ _ _ _ hc hj' hd hv ja,ck⟩

variable (target : Target_d pairs w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sz : card Y μ)
    (co : Check_d M b o t) (top' : Top_d (M := M) P K o) (pre : Preord_d M P K)
    (book : Matrix.Free_d M w P K L)
include target inf lt sz co top' pre book

theoremₛ block (gen : Generic_d M D V D Ω) (gb : Ω b) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀) :
    ∃ f, Escapes_d (pairing ez) (e₀ w) (e₀ κ) f := by
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  obtain_dep ⟨_,_,palette,paint⟩ := fixed₀.2.2.2.1
  have rows := fixed₀.2.2.1
  obtain_dep ⟨U,vis⟩ := visible Z b t E D V
  have incl p hp := ((vis p).mp hp).2.1
  exact escape Z hw target inf lt sz paint fixed₀.1 vis
    (fun p hp => finite_rows Z hw rows paint p (incl p hp))
    (fun p hp => colored Z rows palette paint p (incl p hp))
    (row_limits Z hw sys fs rows paint along hd hv vis)
    (row_dense Z hw sys fs rows paint fixed₀.1 along hd hv vis)
    rows sub (sys.conditions.1.transitive.memberSubset ha)
    (fun _ hi => axes Z hw fixed₀ sys fs along loaded hd hv sub cp ck first hi)
    co top' pre book (sys.stages _ _ _ hd hv) gen ez e₀ chk full inj gb

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
