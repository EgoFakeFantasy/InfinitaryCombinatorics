import GuardrailTraces

/-! Read colors from a small trace table and verify the assignments. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
section
variable (M : Structure.{u})

set_predicate Stroke_d / stroke_m (g c i y) in M :=
  ⟪∃ D T x B, kpair_sat_l(c,D,T) ∧ entry_sat_l(i,x,g) ∧
    Trace_d(x,D,B) ∧ entry_sat_l(B,y,T)⟫

set_predicate Choose_d / choose_m (X g c i y) in M :=
  ⟪(∃ z ∈ X, Stroke_d(g,c,i,z)) → Stroke_d(g,c,i,y)⟫

set_predicate Decodes_d / decodes_m (I X g c h) in M :=
  ⟪∀ i ∈ I, ∀ y, entry_sat_l(i,y,h) → Choose_d(X,g,c,i,y)⟫
end

/-- Every code yields at least one full assignment. A default
color handles the coordinates not mentioned by the code. -/
theoremₛ decode (I g c : M.Domain) (base : M.mem x X) :
    ∃ h, func h I X ∧ Decodes_d M I X g c h := by
  let ρ := (((Definable.nilEnv I).push X).push g).push c
  let φ : BinarySchema 3 := {
    code := closedₛ choose_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ Choose_d M X g c i y :=
    readₛ choose_sat_l M Z.1 ((ρ.push i).push y)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := X) (by
    intro i _
    by_cases ok : ∃ z, M.mem z X ∧ Stroke_d M g c i z
    · obtain_dep ⟨z,hz,hit⟩ := ok
      exact ⟨z,hz,(rel i z).mpr (fun _ => hit)⟩
    exact ⟨x,base,(rel i x).mpr (fun found => (ok found).elim)⟩)
  exact ⟨h,fn,fun i _ y iy => (rel i y).mp (law i y iy)⟩

/-- Decode a correctly formed table on the separated part.
It does not matter how the decoder handles collisions elsewhere. -/
theoremₛ recover (fn : func f A X) (sub : M.MemberSubset A I)
    (sep : ∀ i, M.mem i A → ∀ j, M.mem j A → ∀ x y U,
      ent i x g → ent j y g → Trace_d M x D U → Trace_d M y D U → i = j)
    (ff : func F A W) (ok : ∀ i v, ent i v F → Paint_d M g D f i v)
    (ran : ∀ v, M.mem v T ↔ ∃ i, ent i v F) (key : KPair_d M c D T)
    (full : func h I X) (read : Decodes_d M I X g c h) :
    ∀ i y, ent i y f → ent i y h := by
  intro i y iy
  have hi := fn.input_mem_of_pairMember iy
  obtain_dep ⟨z,_,iz⟩ := full.2.2 i (sub i hi)
  obtain_dep ⟨v,_,iv⟩ := ff.2.2 i hi
  obtain_dep ⟨x,u,B,ix,cut,iu,tag⟩ := ok i v iv
  have write : Stroke_d M g c i u := ⟨D,T,x,B,key,ix,cut,v,tag,(ran v).mpr ⟨i,iv⟩⟩
  obtain_dep ⟨d,t,x',B',pair,ix',cut',v',tag',hv⟩ :=
    read i (sub i hi) z iz ⟨u,fn.output_mem_of_pairMember iu,write⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
  obtain_dep ⟨j,jv⟩ := (ran v').mp hv
  obtain_dep ⟨x'',a,C,jx,tr,ja,tg⟩ := ok j v' jv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' tg
  have eq := sep i hi j (ff.input_mem_of_pairMember jv) x' x'' B' ix' jx cut' tr
  subst j
  exact fn.1.2 i z y ja iy ▸ iz

end Guardrail
end InfinitaryCombinatorics.CountableSupport
