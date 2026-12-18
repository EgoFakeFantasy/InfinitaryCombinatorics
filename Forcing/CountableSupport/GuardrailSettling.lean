import GuardrailImage

/-! Reduce simultaneous ultrafilter requirements to compatibility with a single sequence and a finite amalgamation property. -/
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
open FilterZF Stem.Limit
section
variable (M : Structure.{u})

set_predicate Joint_d / joint_m (P Q x z) in M :=
  ⟪∃ v ∈ P, entry_sat_l(v,x,Q) ∧ entry_sat_l(v,z,Q)⟫

set_predicate OpenTrials_d / openTrials_m (P Q S x y B) in M :=
  ⟪∀ k ∈ B, ∀ z ∈ P, Bounding.mark_sat_l(S,y,k,z) → Joint_d(P,Q,x,z)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- Within a color class, finitely many labels compatible with x
are jointly compatible with x. -/
set_predicate Amalgam_d / amalgam_m (w P Q A c) in M using I₀ :=
  ⟪∀ x ∈ P, ∀ L, L ⊆ P → finite_sat_l(w,L) →
    (∀ z ∈ L, entry_sat_l(z,c,A) ∧ Joint_d(P,Q,x,z)) →
    ∃ v ∈ P, entry_sat_l(v,x,Q) ∧ ∀ z ∈ L, entry_sat_l(v,z,Q)⟫

set_predicate Settles_d / settles_m (w P Q A c W h U) in M using I₀ :=
  ⟪∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,P) → Mono_d(A,c,f) →
    ∀ z ∈ P, entry_sat_l(z,c,A) → Bounding.mark_sat_l(W,h,f,z) →
      ∀ x ∈ P, entry_sat_l(x,z,Q) → ∃ B ∈ U,
        ∀ k ∈ B, ∀ v ∈ P, entry_sat_l(k,v,f) → Joint_d(P,Q,x,v)⟫
end

theoremₛ beyond (hw : M.IsOmega w) (filter : Free pairs w U) (hn : M.mem n w) :
    ∃ B, M.mem B U ∧ ∀ k, M.mem k B → M.mem n k := by
  obtainₛ T,pow := ⟪𝒫(w)⟫
  obtainₛ D,cut := ⟪k ∈ w | n ∉ k⟫
  obtainₛ B,neg := ⟪k ∈ w | k ∉ D⟫
  have large := maximal_decides_d kp pow filter.ultra (fun k hk => ((cut k).mp hk).1) neg
  refine ⟨B,large.resolve_left (fun h => ?_),fun k hk => ?_⟩
  · obtain_dep ⟨k,_,nk,hk⟩ := late Z hw filter h hn
    exact ((cut k).mp hk).2 nk
  obtain ⟨kw,no⟩ := (neg k).mp hk
  exact Classical.byContradiction fun h => no ((cut k).mpr ⟨kw,h⟩)

theoremₛ open_trials (hw : M.IsOmega w) (filter : Free pairs w U)
    (one : Single_d M w X P S) (g : Graded_d pairs w X R S P A c W h)
    (settle : Settles_d pairs w P Q A c W h U) (hx : M.mem x P)
    (hy : M.mem y X) (root : ∀ z, M.mem z P → ent y z R → ent x z Q) :
    ∃ B, M.mem B U ∧ OpenTrials_d M P Q S x y B := by
  obtain ⟨col,d⟩ := g y hy
  rcases d with ⟨n,hn,tail⟩ | ⟨z,hz,yz,zc,f,fn,out,read⟩
  · obtain_dep ⟨B,hb,far⟩ := beyond Z hw filter hn
    exact ⟨B,hb,fun k hk p hp m =>
      (tail k (filter.ultra.1.1 B hb k hk) (far k hk) p hp m).elim⟩
  have mono' : Mono_d M A c f := by
    intro k u ku
    have hk := fn.input_mem_of_pairMember ku
    have hu := fn.output_mem_of_pairMember ku
    exact col k hk u hu (read k hk u hu ku)
  obtain_dep ⟨B,hb,all⟩ := settle f fn mono' z hz zc out x hx (root z hz yz)
  refine ⟨B,hb,fun k hk u hu m => ?_⟩
  have kw := filter.ultra.1.1 B hb k hk
  obtain_dep ⟨v,hv,kv⟩ := fn.2.2 k kw
  exact one y hy k kw v hv u hu (read k kw v hv kv) m ▸ all k hk v hv kv

end Guardrail
end InfinitaryCombinatorics.CountableSupport
