import EDColumns

/-! The ground selector retains its witness for each list position. Only the latter fact will be used in extensions. -/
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (M : Structure.{u}) in
set_predicate Assign_d / assign_m (R A x z) in M :=
  ⟪∃ h f y, kpair_sat_l(x,h,f) ∧ Mono_d(A,y,f) ∧
    entry_sat_l(z,y,A) ∧ Aligned_d(R,h,f,z)⟫

theoremₛ selector (hw : M.IsOmega w) (idx : Indices_d pairs w γ μ H F R)
    (space : M.IsFunctionSpace pairs F w μ) (ps : Stock_d pairs w μ θ P Y)
    (paint : Paint_d pairs μ P Y A) :
    ∃ W, Selector_d pairs w H P Y A W ∧ Reads_d M R W := by
  obtainₛ T,ft := ⟪w ⟶ P⟫ using pairs
  obtainₛ L,box := ⟪H × T⟫ using pairs
  obtainₛ X,sub := ⟪x ∈ L | ∃ h f y, kpair_sat_l(x,h,f) ∧ y ∈ Y ∧ Mono_d(A,y,f)⟫
  let ρ := ((Definable.nilEnv w).push R).push A
  let φ : BinarySchema 2 := {
    code := closedₛ assign_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x z : φ.denote ρ x z ↔ Assign_d M R A x z :=
    readₛ assign_sat_l M Z.1 ((ρ.push x).push z)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W,fw,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := P) (by
    intro x hx
    obtain_dep ⟨xl,h,f,y,pair,hy,mono⟩ := (sub x).mp hx
    obtain_dep ⟨a,ha,u,hu,pair'⟩ := (box x).mp xl
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    have fn := (ft f).mp hu
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨p,hp,op⟩ := fn.2.2 o ho
    obtain_dep ⟨s,t,c,m,tag,hs,hc,hm,gt⟩ := unpack Z ps hp
    obtain_dep ⟨r,v,d,n,tag',gv,code⟩ := paint.2 p y (mono o p op)
    obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag tag'
    have eq := length_unique Z gt gv
    subst n
    obtain_dep ⟨v,fn',res⟩ := response Z idx space ha paint fn mono code
    obtain_dep ⟨z,zp⟩ := Matrix.triple Z s v c
    have hz := pack Z ps zp hs hc hm fn'
    refine ⟨z,hz,(rel x z).mpr ⟨h,f,y,pair,mono,colour Z paint hz ⟨s,v,c,m,zp,fn',code⟩,?_⟩⟩
    exact fun i j ij => res i j ((position_iff zp).mp ij))
  refine ⟨W,?_,?_⟩
  · intro h hh f fn y hy mono
    obtain_dep ⟨x,tag⟩ := (pairs).total h f
    have hx := (sub x).mpr ⟨(box x).mpr ⟨h,hh,f,(ft f).mpr fn,tag⟩,h,f,y,tag,hy,mono⟩
    obtain_dep ⟨z,hz,xz⟩ := fw.2.2 x hx
    obtain_dep ⟨a,g,d,tag',gd,zd,_⟩ := (rel x z).mp (law x z xz)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨p,_,op⟩ := fn.2.2 o ho
    have eq := paint.1.1.2 p d y (gd o p op) (mono o p op)
    subst d
    refine ⟨z,hz,⟨x,tag,xz⟩,zd,?_⟩
    rintro u _ ⟨v,uv,vu⟩
    exact fw.1.2 x z u xz (kpair_unique_l M Z.1 uv tag ▸ vu)
  rintro h f z ⟨x,tag,xz⟩
  obtain_dep ⟨a,g,_,tag',_,_,align⟩ := (rel x z).mp (law x z xz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact align

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
