import EDLabels
import StemHigh

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
open FilterZF
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (ps : Stock_d pairs w μ θ P Y)
include ps

theoremₛ unpack (hp : M.mem p P) :
    ∃ s v c m, key p s v c ∧ word w s ∧ M.mem c θ ∧ M.mem m w ∧ func v m μ := by
  obtain_dep ⟨S,V,L,K,stems,lists,mix,_,box,_⟩ := ps
  obtain_dep ⟨s,hs,t,ht,pair⟩ := (box p).mp hp
  obtain_dep ⟨v,hv,c,hc,tag⟩ := (mix t).mp ht
  obtain_dep ⟨m,hm,fn⟩ := (lists v).mp hv
  exact ⟨s,v,c,m,⟨t,pair,tag⟩,(stems s).mp hs,hc,hm,fn⟩

theoremₛ pack (tag : key p s v c) (hs : word w s) (hc : M.mem c θ)
    (hm : M.mem m w) (fn : func v m μ) : M.mem p P := by
  obtain_dep ⟨S,V,L,K,stems,lists,mix,_,box,_⟩ := ps
  obtain_dep ⟨t,pair,tag'⟩ := tag
  exact (box p).mpr ⟨s,(stems s).mpr hs,t,(mix t).mpr
    ⟨v,(lists v).mpr ⟨m,hm,fn⟩,c,hc,tag'⟩,pair⟩

theoremₛ colours :
    ∃ A, Paint_d pairs μ P Y A := by
  let ρ := (Definable.nilEnv μ).push μ
  let φ : BinarySchema 1 := {
    code := closedₛ shade_m (.bound 2) (.bound 1) .newest }
  have rel p y : φ.denote ρ p y ↔ Shade_d pairs μ p y :=
    readₛ shade_sat_l pairs Z.1 ((ρ.push p).push y)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨A,paint,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := Y) (by
    intro p hp
    obtain_dep ⟨s,v,c,m,tag,hs,hc,hm,fn⟩ := unpack Z ps hp
    obtain_dep ⟨y,code⟩ := Matrix.triple Z s m c
    refine ⟨y,?_,(rel p y).mpr ⟨s,v,c,m,tag,fn,code⟩⟩
    obtain_dep ⟨S,V,L,K,stems,_,_,pal,_,box⟩ := ps
    obtain_dep ⟨t,pair,tag'⟩ := code
    exact (box y).mpr ⟨s,(stems s).mpr hs,t,(pal t).mpr ⟨m,hm,c,hc,tag'⟩,pair⟩)
  exact ⟨A,paint,fun p y py => (rel p y).mp (law p y py)⟩

omit ps in
theoremₛ colour (paint : Paint_d pairs μ P Y A) (hp : M.mem p P)
    (view : Shade_d pairs μ p y) : ent p y A := by
  obtain_dep ⟨z,_,pz⟩ := paint.1.2.2 p hp
  exact shade_unique Z (paint.2 p z pz) view ▸ pz

omit ps in
theoremₛ recover (paint : Paint_d pairs μ P Y A) (py : ent p y A)
    (code : key y s m c) : ∃ v, key p s v c ∧ func v m μ := by
  obtain_dep ⟨r,v,d,n,tag,fn,tag'⟩ := paint.2 p y py
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique code tag'
  exact ⟨v,tag,fn⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
