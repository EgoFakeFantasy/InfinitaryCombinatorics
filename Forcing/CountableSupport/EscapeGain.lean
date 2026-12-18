import EscapeRead

/-! For every name, find one cutoff beyond which each coordinate beats the name arbitrarily late. Use the same sequence of readings for all names. -/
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
variable (M : Structure.{u}) in
set_predicate Win_d / win_m (w b t P L D V N i k q) in M :=
  ⟪∃ n ∈ w, k ∈ n ∧ Beats_d(w,b,t,P,L,D,V,N,i,n,q)⟫

variable (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sz : card Y μ)
    (paint : Tint_d M b P E Y C T Q) (family : Family_d pairs w δ Y H)
    (vis : Visible_d M b t E D V U) (smallRows : FiniteRows_d pairs w U T)
    (col : Colored_d M δ Y U T Q) (lim : Limits_d pairs w D V U H T Q)
include hw target inf lt sz paint family vis smallRows col lim
variable (dense : Dense_set_d M D V D U)
    (rows : Rows_d pairs w b P δ E) (sub : M.MemberSubset κ α)
    (last : M.MemberSubset α δ) (axes : ∀ i, M.mem i κ → Axis pairs i b t P K D V)
    (co : Check_d M b o t) (top' : Top_d (M := M) P K o) (pre : Preord_d M P K)
    (book : Matrix.Free_d M w P K L)
include dense rows sub last axes co top' pre book

omit sub in
theoremₛ dense_tail (row : Row_stage_d M α D V b) (table : Bounding.Table M w D V N) :
    ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i → ∀ k, M.mem k w →
      ∀ p, M.mem p D → ∃ q, M.mem q D ∧ ent q p V ∧ Win_d M w b t P L D V N i k q := by
  obtain_dep ⟨a,ha,clear⟩ := clear_all Z hw target inf lt sz paint family vis smallRows col lim table
  refine ⟨a,ha,fun i hi ai k hk p hp => ?_⟩
  obtain_dep ⟨j,B,R,C',J,W,ext,link,cw⟩ := (axes i hi).step
  obtain_dep ⟨r,⟨hr,_,rp⟩,ru⟩ := dense.2 p hp (nz Z hp)
  obtain_dep ⟨n,hn,kn,y,hy,yr,ready⟩ := prepare Z ext link cw pre row last hw rows vis co top' book ru hk
  have hd := ((vis y).mp hy).1
  have yp := table.trans _ _ _ hd hr hp yr rp
  apply Classical.byContradiction
  intro no
  exact clear i hi ai n hn y hy
    ⟨ready,fun q hq qy win => no ⟨q,hq,table.trans _ _ _ hq hd hp qy yp,n,hn,kn,win⟩⟩

variable (row : Row_stage_d M α D V b)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀)
include row gen ez chk full inj

theoremₛ escape (gb : Ω b) : ∃ f, Escapes_d (pairing ez) (e₀ w) (e₀ κ) f := by
  obtain_dep ⟨f,bf,read⟩ := witnesses Z row gen ez e₀ chk full inj hw sub axes book
  refine ⟨f,bf,fun y fy => ?_⟩
  obtain_dep ⟨s,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) y
  obtain_dep ⟨N,table,meaning⟩ := Bounding.name_table Z row.order w b s
  obtain_dep ⟨a,ha,win⟩ := dense_tail Z hw target inf lt sz paint family vis smallRows col lim dense rows last axes co top' pre book row table
  have mem {x y} : (large).mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  refine ⟨e₀ a,mem.mpr ha,?_⟩
  rintro j hj aj g jg ⟨l,hl,bound⟩
  obtain ⟨i,hi,rfl⟩ := (full κ j).mp hj
  obtain ⟨k,hk,rfl⟩ := (full w l).mp hl
  let ρ := ((((((((((Definable.nilEnv w).push w).push b).push t).push P).push L).push D).push V).push N).push i).push k
  let φ : UnarySchema 10 := {
    code := closedₛ win_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ Win_d M w b t P L D V N i k q :=
    readₛ win_sat_l M Z.1 (ρ.push q) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,ok⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,qp,hit⟩ := win i hi (mem.mp aj) k hk p hp
    exact ⟨q,hq,qp,(rel q).mpr hit⟩)
  obtain_dep ⟨n,hn,kn,m,hm,digit,x,xm,mark'⟩ := (rel q).mp ok
  have nx := meaning Ω gen gb ez e₀ chk full inj y val fy q gq n x mark'
  have nm := read i hi g jg q gq n hn m hm digit
  rcases bound _ (mem.mpr hn) (mem.mpr kn) _ _ nm nx with eq | mx
  · exact KP.mem_irrefl_d kp x (inj eq ▸ xm)
  exact KP.mem_irrefl_d kp m (((hw.isOrdinal kp).mem hm).transitive x xm m (mem.mp mx))

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
