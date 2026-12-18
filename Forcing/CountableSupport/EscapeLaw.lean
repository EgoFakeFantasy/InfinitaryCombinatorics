import EscapeBlock

/-! Object ZFC proves linear unboundedness of the initial block after the full adaptive iteration, without a continuum hypothesis. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Unbounded_d / unbounded_m (w κ) in M using I₀ :=
  ⟪∃ f, Escapes_d(w,κ,f)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate BlockLaw_d / blockLaw_m () in M using I₀ :=
  ⟪∀ w b t P Y A H W E T Q B δ F G S, Formula.satisfies_isOmega_iff(w) →
    Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) →
    row_system_sat_l(δ,F,G,b) → row_system_supp_sat_l[false] (w,F) →
    Along_d(w,b,t,P,E,H,T,Q,δ,F,G) → Loaded_d(δ,b,S,F,G) →
    ∀ α D V κ K u v, entry_sat_l(α,D,F) → entry_sat_l(α,V,G) → κ ⊆ α →
    check_sat_l(b,P,u) → check_sat_l(b,K,v) → (∀ i ∈ κ, Pick_d(S,i,u,v,t)) →
    ∀ μ o L a c, Target_d(w,κ) → Formula.satisfies_isInfiniteCardinal_iff(w,μ) →
    μ ∈ κ → Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) →
    check_sat_l(b,o,t) → top_sat_l(P,K,o) → preord_sat_l(P,K) → Matrix.Free_d(w,P,K,L) →
    check_sat_l(b,w,a) → check_sat_l(b,κ,c) →
    force_all_anchor_sat_l[⟨unbounded_m (.bound 1) .newest,unbounded_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[c,a],D,V,D)⟫

noncomputable def blockLaw : Sentence := ⟨blockLaw_m,blockLaw_m_freeClosed⟩

/-- A common initial block of checked Cohen factors supplies LCU for
eventual domination at every regular length above the palette size. -/
theoremₛ derives_block : Derives ZFC blockLaw := by
  apply Values.derive_on_countable_grounds
  intro M Z enum onto η
  apply (blockLaw_sat_l (pairing Z) Z.1 η).mpr
  intro w b t P Y A H W E T Q B δ F G S hw fixed₀ sys fs along loaded
    α D V κ K u v hd hv sub cp ck first μ o L a c target inf lt sz co top' pre book ca cc p hp ne
  have row := sys.stages _ _ _ hd hv
  have z := ZFC.models_zf_l Z
  have name {v r} (h : Check_d M b v r) := check_name_l M (check_range_l M z) row.base h
  let ρ : Env M 2 := ⟨Surface.sp_cons c (Surface.sp_cons a Fin.elim0),fun _ => D⟩
  apply forces_countable_l row.order z enum onto (unbounded_m (.bound 1) .newest)
    (unbounded_m_freeClosed _ _ rfl rfl) ρ
    (Fin.cases (name cc) (Fin.cases (name ca) (fun i => Fin.elim0 i))) hp ne
  intro U gen gp ξ val
  have gb := gen.upward p b gp row.base (row.top p hp)
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order z gen gb
  apply (unbounded_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change Unbounded_d _ (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w a ca)
  have ec : ξ.bound 0 = e κ := qval_unique_l (val 0) (chk κ c cc)
  rw [ea,ec]
  exact block Z hw fixed₀ sys fs along loaded hd hv sub cp ck first
    target inf lt sz co top' pre book gen gb ez e chk full inj

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
