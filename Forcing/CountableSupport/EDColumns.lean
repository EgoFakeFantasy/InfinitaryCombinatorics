import EDPalette
import GuardrailLine

/-! At each slot of a monochromatic sequence, read the entire column before allocating the new index. -/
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
section
variable (M : Structure.{u})
set_predicate Position_d / position_m (p i j) in M :=
  ⟪∃ s v c, Matrix.triple_sat_l(p,s,v,c) ∧ entry_sat_l(i,j,v)⟫

set_predicate Uses_d / uses_m (p j) in M :=
  ⟪∃ i, Position_d(p,i,j)⟫

set_predicate Column_d / column_m (f i g) in M :=
  ⟪∀ k p a, entry_sat_l(k,p,f) → Position_d(p,i,a) → entry_sat_l(k,a,g)⟫

set_predicate Response_d / response_m (R h f i j) in M :=
  ⟪∃ g, Bounding.mark_sat_l(R,h,g,j) ∧ Column_d(f,i,g)⟫

set_predicate Aligned_d / aligned_m (R h f z) in M :=
  ⟪∀ i j, Position_d(z,i,j) → Response_d(R,h,f,i,j)⟫

set_predicate Reads_d / reads_m (R W) in M :=
  ⟪∀ h f z, Bounding.mark_sat_l(W,h,f,z) → Aligned_d(R,h,f,z)⟫
end

theoremₛ position_iff (tag : key p s v c) : Position_d M p i j ↔ ent i j v := by
  constructor
  · rintro ⟨r,u,d,tag',ij⟩
    obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag tag'
    exact ij
  exact fun ij => ⟨s,v,c,tag,ij⟩

theoremₛ column (paint : Paint_d pairs μ P Y A) (fn : func f w P)
    (mono : Mono_d M A y f) (code : key y s m c) (hi : M.mem i m) :
    ∃ g, func g w μ ∧ Column_d M f i g := by
  obtainₛ T,_rng,g,fg,law :=
    ⟪k ∈ w ↦ j | ∃ p, entry_sat_l(k,p,f) ∧ Position_d(p,i,j)⟫ using pairs
  case total =>
    intro k hk
    obtain_dep ⟨p,_,kp⟩ := fn.2.2 k hk
    obtain_dep ⟨v,tag,gv⟩ := recover Z paint (mono k p kp) code
    obtain_dep ⟨j,_,ij⟩ := gv.2.2 i hi
    exact ⟨j,p,kp,(position_iff tag).mpr ij⟩
  case unique =>
    rintro k _ j a ⟨p,kp,pj⟩ ⟨q,kq,qa⟩
    have eq := fn.1.2 k p q kp kq
    subst q
    obtain_dep ⟨v,tag,gv⟩ := recover Z paint (mono k p kp) code
    exact gv.1.2 i j a ((position_iff tag).mp pj) ((position_iff tag).mp qa)
  refine ⟨g,⟨fg.1,fg.2.1,?_⟩,fun k p a kp pa =>
    (law k a).mpr ⟨fn.input_mem_of_pairMember kp,p,kp,pa⟩⟩
  intro k hk
  obtain_dep ⟨j,_,kj⟩ := fg.2.2 k hk
  obtain_dep ⟨_,p,kp,pj⟩ := (law k j).mp kj
  obtain_dep ⟨v,tag,gv⟩ := recover Z paint (mono k p kp) code
  exact ⟨j,gv.output_mem_of_pairMember ((position_iff tag).mp pj),kj⟩

theoremₛ response (idx : Indices_d pairs w γ μ H F R)
    (space : M.IsFunctionSpace pairs F w μ) (hh : M.mem h H)
    (paint : Paint_d pairs μ P Y A) (fn : func f w P)
    (mono : Mono_d M A y f) (code : key y s m c) :
    ∃ v, func v m μ ∧ ∀ i j, ent i j v → Response_d M R h f i j := by
  let ρ := (((Definable.nilEnv w).push R).push h).push f
  let φ : BinarySchema 3 := {
    code := closedₛ response_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i j : φ.denote ρ i j ↔ Response_d M R h f i j :=
    readₛ response_sat_l M Z.1 ((ρ.push i).push j)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨v,gv,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := m) (Y := μ) (by
    intro i hi
    obtain_dep ⟨g,fg,reads⟩ := column Z paint fn mono code hi
    obtain_dep ⟨j,hj,tag⟩ := encode Z idx hh ((space g).mpr fg)
    exact ⟨j,hj,(rel i j).mpr ⟨g,tag,reads⟩⟩)
  exact ⟨v,gv,fun i j ij => (rel i j).mp (law i j ij)⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
