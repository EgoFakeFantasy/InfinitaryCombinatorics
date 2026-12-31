import EscapeIndices
import EscapeDigit

/-! Disjoint petals permit simultaneous changes even though the order at later coordinates can be a name. -/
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
set_predicate Write_d / write_m (b t P L D V f l n k q) in M :=
  ⟪∃ i p, entry_sat_l(k,i,l) ∧ entry_sat_l(i,p,f) ∧ entry_sat_l(q,p,V) ∧
      Same_d(i,p,q) ∧ Says_d(b,t,P,L,D,V,i,n,k,q)⟫

theoremₛ write_sequence (fn : func f A U)
    (ready : ∀ i p, ent i p f → Ready_d M w b t P L D V U i n p)
    (seq : func l w X) (sub : M.MemberSubset X A) :
    ∃ J, func J w U ∧ ∀ k q, ent k q J → Write_d M b t P L D V f l n k q := by
  let ρ := (((((((((Definable.nilEnv w).push b).push t).push P).push L).push D).push V).push f).push l).push n
  let φ : BinarySchema 9 := {
    code := closedₛ write_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k q : φ.denote ρ k q ↔ Write_d M b t P L D V f l n k q :=
    readₛ write_sat_l M Z.1 ((ρ.push k).push q)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fj,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := U) (by
    intro k hk
    obtain_dep ⟨i,hi,ki⟩ := seq.2.2 k hk
    obtain_dep ⟨p,_,ip⟩ := fn.2.2 i (sub i hi)
    obtain_dep ⟨q,hq,hit⟩ := (ready i p ip).2 k hk
    exact ⟨q,hq,(rel k q).mpr ⟨i,p,ki,ip,hit⟩⟩)
  exact ⟨J,fj,fun k q kq => (rel k q).mp (law k q kq)⟩

theoremₛ transfer (paint : Tint_d M b P E Y C T Q)
    (hp : M.mem p E) (hq : M.mem q E) (same' : Same_d M i p q) (ne : x ≠ i) :
    (ent p x T ↔ ent q x T) ∧ ∀ y, Allows_d M Q p x y → Allows_d M Q q x y := by
  refine ⟨(paint.1 p hp x).trans ((exists_congr fun s => same' x ne s).trans
    (paint.1 q hq x).symm),?_⟩
  intro y ok
  obtain_dep ⟨hy,z,hz,az,s,cs,xs⟩ := (paint.2 p hp x y).mp ok
  exact (paint.2 q hq x y).mpr ⟨hy,z,hz,az,s,cs,(same' x ne s).mp xs⟩

variable (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sz : card Y μ)
    (paint : Tint_d M b P E Y C T Q) (family : Family_d pairs w δ Y H)
    (vis : Visible_d M b t E D V U) (smallRows : FiniteRows_d pairs w U T)
    (col : Colored_d M δ Y U T Q) (lim : Limits_d pairs w D V U H T Q)
include hw target inf lt sz paint family vis smallRows col lim

/-- First thin the original conditions. Select distinct coordinates off the
root and only then raise their digits. All shared colours stay fixed. -/
theoremₛ edit_cluster (co : Often_d M κ A) (fn : func f A U)
    (ready : ∀ i p, ent i p f → Ready_d M w b t P L D V U i n p) :
    ∃ J, func J w U ∧ Cluster_d M w D V J ∧ ∀ k q, ent k q J →
      ∃ i p, ent i p f ∧ ent q p V ∧ Says_d M b t P L D V i n k q := by
  obtain_dep ⟨S,W,finite,colors,read⟩ := Guardrail.indexed Z fn smallRows col
  obtain_dep ⟨B,R,g,d,fg,shared⟩ := thin Z hw target.1 target.2 inf lt sz co finite colors
  obtain_dep ⟨X,l,xb,out,inj⟩ := many Z hw target d.2.1 d.2.2.1
  obtain_dep ⟨J,fj,written⟩ := write_sequence Z fn ready inj.1 (fun i hi => d.1 i (xb i hi))
  have original i p (ip : ent i p f) := ((vis p).mp (fn.output_mem_of_pairMember ip)).2.1
  have edited k q (kq : ent k q J) := ((vis q).mp (fj.output_mem_of_pairMember kq)).2.1
  have toOld k q i p (kq : ent k q J) (ip : ent i p f) (eq : Same_d M i p q)
      x (qx : ent q x T) : ent i x S := by
    apply ((read i p ip).1 x).mpr
    by_cases e : x = i
    · subst x
      exact (paint.1 p (original i p ip) i).mpr (ready i p ip).1
    exact (transfer paint (original i p ip) (edited k q kq) eq e).1.mpr qx
  refine ⟨J,fj,on_sequence Z hw smallRows col family lim fj d.2.2.1 fg ?_ ?_ ?_,?_⟩
  · intro k q kq x hx
    obtain_dep ⟨i,p,ki,ip,_,eq,_⟩ := written k q kq
    have hi := inj.1.output_mem_of_pairMember ki
    have ne : x ≠ i := fun e => out i hi (e ▸ hx)
    exact (transfer paint (original i p ip) (edited k q kq) eq ne).1.mp
      (((read i p ip).1 x).mp (d.2.2.2.1 i (xb i hi) x hx))
  · intro k q m r kq mr ne x qx rx
    obtain_dep ⟨i,p,ki,ip,_,eq,_⟩ := written k q kq
    obtain_dep ⟨j,s,mj,js,_,eq',_⟩ := written m r mr
    exact d.2.2.2.2 i (xb _ (inj.1.output_mem_of_pairMember ki))
      j (xb _ (inj.1.output_mem_of_pairMember mj)) (fun e => ne (inj.2 k m j (e ▸ ki) mj))
      x (toOld k q i p kq ip eq x qx) (toOld m r j s mr js eq' x rx)
  · intro k q kq x hx
    obtain_dep ⟨i,p,ki,ip,_,eq,_⟩ := written k q kq
    have hi := inj.1.output_mem_of_pairMember ki
    have ne : x ≠ i := fun e => out i hi (e ▸ hx)
    obtain_dep ⟨y,xy,ok⟩ := shared i (xb i hi) x hx
    have px := ((read i p ip).1 x).mp (d.2.2.2.1 i (xb i hi) x hx)
    exact ⟨y,xy,(transfer paint (original i p ip) (edited k q kq) eq ne).2 y
      (((read i p ip).2 x px y).1 ok)⟩
  intro k q kq
  obtain_dep ⟨i,p,_,ip,qp,_,say⟩ := written k q kq
  exact ⟨i,p,ip,qp,say⟩

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
