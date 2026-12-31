import EDKit
import GuardrailTruth
import GuardrailConclusion
import GuardrailChoiceLaw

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
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Different_d / different_m (w S) in M using I₀ :=
  ⟪∃ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) ∧
    ∀ j g, entry_sat_l(j,g,S) → ¬ Stem.matches_sat_l(w,x,g)⟫

theoremₛ filter_set (O : order D V D) (gen : Generic_d M D V D Ω) (gb : Ω b)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e₀ v))
    (inj : Function.Injective e₀)
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ x, M.mem x a ∧ e₀ x = y) :
    ∃ G, (large).MemberSubset G (e₀ D) ∧ Generic_d M D V D (fun p => e₀ p ∈ G) := by
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf (gen.proper b gb).1
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) name.1
  have read := gname_value_l zf O gen name vg e₀ chk
  have eq : (fun p => e₀ p ∈ G) = Ω := by
    funext p
    apply propext
    exact (read (e₀ p)).trans ⟨fun ⟨_,hp,h⟩ => inj h ▸ hp, fun hp => ⟨p,hp,rfl⟩⟩
  refine ⟨G,?_,eq.symm ▸ gen⟩
  intro y hy
  obtain_dep ⟨p,hp,rfl⟩ := (read y).mp hy
  exact (full D _).mpr ⟨p,(gen.proper p hp).1,rfl⟩

include Z in
theoremₛ ordered (ed : Ed_d M D P Q) : order P Q P := {
  refl := (pre ed).1
  trans := (pre ed).2
  zero := fun p _ h => (KP.mem_irrefl_d kp P ((ed.2 p P).mp h).2.1).elim }

theoremₛ adds (hw : M.IsOmega w) (lt : M.mem w μ)
    (ps : Stock_d pairs w μ θ D Y) (real : Realizes_d pairs w μ D S V)
    (gen : Generic_d M D V D Ω) (gb : Ω b) (e₀ : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e₀ v))
    (inj : Function.Injective e₀) (full : ∀ a y, y ∈ e₀ a ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    (ez : (large).Models ZFC) :
    Different_d (pairing ez) (e₀ w) (e₀ S) := by
  obtain_dep ⟨_,J,rows,sub,ed⟩ := real
  obtain_dep ⟨G,hg,generic'⟩ := filter_set Z (ordered Z ed) gen gb e₀ chk inj full
  obtain_dep ⟨x,fx,diff⟩ := generic Z ez e₀ inj full hw lt ps ed rows hg generic'
  refine ⟨x,fx,?_⟩
  intro i f v
  obtain_dep ⟨j,g,⟨u,tag,hu⟩,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e₀ inj full v
  exact diff j g ⟨u,tag,sub u hu⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
