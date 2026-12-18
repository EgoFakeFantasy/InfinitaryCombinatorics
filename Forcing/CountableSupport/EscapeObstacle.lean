import EscapeDrift

/-! Cofinal obstructions at one digit would produce a cluster point. A decision below it contradicts a later, larger digit. -/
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
section
variable (M : Structure.{u})
set_predicate Beats_d / beats_m (w b t P L D V N i n q) in M :=
  ⟪∃ k ∈ w, Says_d(b,t,P,L,D,V,i,n,k,q) ∧ ∃ x ∈ k, Bounding.mark_sat_l(N,n,x,q)⟫

set_predicate Barrier_d / barrier_m (w b t P L D V N U n i p) in M :=
  ⟪Ready_d(w,b,t,P,L,D,V,U,i,n,p) ∧
    ∀ q ∈ D, entry_sat_l(q,p,V) → ¬ Beats_d(w,b,t,P,L,D,V,N,i,n,q)⟫

set_predicate Clear_d / clear_m (w b t P L D V N U κ n a) in M :=
  ⟪∀ i ∈ κ, a ∈ i → ∀ p ∈ U, ¬ Barrier_d(w,b,t,P,L,D,V,N,U,n,i,p)⟫
end

variable (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sz : card Y μ)
    (paint : Tint_d M b P E Y C T Q) (family : Family_d pairs w δ Y H)
    (vis : Visible_d M b t E D V U) (smallRows : FiniteRows_d pairs w U T)
    (col : Colored_d M δ Y U T Q) (lim : Limits_d pairs w D V U H T Q)
include hw target inf lt sz paint family vis smallRows col lim
variable (table : Bounding.Table M w D V N)
include table

theoremₛ cutoff (hn : M.mem n w) :
    ∃ a, M.mem a κ ∧ Clear_d M w b t P L D V N U κ n a := by
  obtainₛ A,cut := ⟪i ∈ κ | ∃ p ∈ U, Barrier_d(w,b,t,P,L,D,V,N,U,n,i,p)⟫
  apply Classical.byContradiction
  intro no
  have co : Often_d M κ A := by
    refine ⟨fun i hi => ((cut i).mp hi).1,fun a ha => ?_⟩
    apply Classical.byContradiction
    intro miss
    exact no ⟨a,ha,fun i hi ai p hp bad => miss ⟨i,(cut i).mpr ⟨hi,p,hp,bad⟩,ai⟩⟩
  let ρ := ((((((((((Definable.nilEnv w).push w).push b).push t).push P).push L).push D).push V).push N).push U).push n
  let φ : BinarySchema 10 := {
    code := closedₛ barrier_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i p : φ.denote ρ i p ↔ Barrier_d M w b t P L D V N U n i p :=
    readₛ barrier_sat_l M Z.1 ((ρ.push i).push p)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := U) (by
    intro i hi
    obtain_dep ⟨_,p,hp,bad⟩ := (cut i).mp hi
    exact ⟨p,hp,(rel i p).mpr bad⟩)
  have bad i p ip := (rel i p).mp (law i p ip)
  obtain_dep ⟨J,fj,⟨q,hq,hit⟩,written⟩ := edit_cluster Z hw target inf lt sz paint family vis smallRows col lim co fn
    (fun i p ip => (bad i p ip).1)
  obtain_dep ⟨r,hr,rq,x,hx,rx⟩ := table.total q hq n hn
  obtain_dep ⟨k,hk,xk,u,ku,s,hs,su⟩ := hit r hr rq x hx
  obtain_dep ⟨i,p,ip,up,y,hy,letter,v,hv,tag,uv⟩ := written k u ku
  have hd := ((vis u).mp (fj.output_mem_of_pairMember ku)).1
  have hu := ((vis p).mp (fn.output_mem_of_pairMember ip)).1
  exact (bad i p ip).2 s hs.1 (table.trans _ _ _ hs.1 hd hu su up)
    ⟨k,hk,⟨y,hy,letter,v,hv,tag,table.trans _ _ _ hs.1 hd hv su uv⟩,
      x,xk,table.down r s hr hs.1 hs.2.2 n x rx⟩

theoremₛ clear_all :
    ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i → ∀ n, M.mem n w →
      ∀ p, M.mem p U → ¬ Barrier_d M w b t P L D V N U n i p := by
  let ρ := ((((((((((Definable.nilEnv w).push w).push b).push t).push P).push L).push D).push V).push N).push U).push κ
  let φ : BinarySchema 10 := {
    code := closedₛ clear_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n a : φ.denote ρ n a ↔ Clear_d M w b t P L D V N U κ n a :=
    readₛ clear_sat_l M Z.1 ((ρ.push n).push a)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := κ) (by
    intro n hn
    obtain_dep ⟨a,ha,ok⟩ := cutoff Z hw target inf lt sz paint family vis smallRows col lim table hn
    exact ⟨a,ha,(rel n a).mpr ok⟩)
  obtain_dep ⟨a,ha,stop⟩ := bound_range Z target.1 target.2 (reflexive_size Z w) fn
  refine ⟨a,ha,fun i hi ai n hn => ?_⟩
  obtain_dep ⟨j,_,nj⟩ := fn.2.2 n hn
  exact (rel n j).mp (law n j nj) i hi ((target.1.1.1.mem hi).transitive a ai j (stop n j nj))

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
