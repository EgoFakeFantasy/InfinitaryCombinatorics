import GuardrailExtract
import GuardrailPrepared

/-! From the stage tests to Fréchet–Knaster on one dense subset of each prefix. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- The guardrails are fixed in advance. Each may use a different
ultrafilter and root book along the very same row. -/
set_predicate Along_d / along_m (w b t P E H T Q δ F G) in M using I₀ :=
  ⟪∀ h ∈ H, ∃ X J K, Catalog_d(w,E,T,Q,h,X) ∧ Sheets_d(w,b,P,δ,X,J) ∧
    Rooted_d(w,δ,X,K,P) ∧ Steps_d(w,b,t,P,X,K,J,δ,F,G)⟫

theoremₛ inhabited (family : Family_d pairs w δ Y H) : ∃ h, M.mem h H := by
  obtainₛ O,emp := ⟪∅[M]⟫
  have sub {A} : M.MemberSubset O A := fun x hx => (emp x hx).elim
  have fn : func O O Y := by
    refine ⟨⟨fun _ h => (emp _ h).elim,?_⟩,?_,fun _ h => (emp _ h).elim⟩
    · rintro i x _ ⟨v,_,h⟩
      exact (emp v h).elim
    · exact fun i => ⟨fun h => (emp i h).elim,fun ⟨_,v,_,h⟩ => (emp v h).elim⟩
  obtain_dep ⟨h,hh,_⟩ := family.2 O sub (ZF.exists_inclusionInjection zf pairs sub) O fn
  exact ⟨h,hh⟩

variable (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (rows : Rows_d pairs w b P δ E)
    (paint : Tint_d M b P E Y C T Q) (family : Family_d pairs w δ Y H)
    (along : Along_d pairs w b t P E H T Q δ F G)
    (hd : ent α D F) (hv : ent α V G) (vis : Visible_d M b t E D V U)
include hw sys fs rows paint along hd hv vis

theoremₛ row_limits : Limits_d pairs w D V U H T Q := by
  intro h hh y R fn fr dr fit
  obtain_dep ⟨X,J,K,cat,book,root,steps⟩ := along h hh
  have thin' := trials_thin Z hw rows paint cat book
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  have start := (prepared Z hw sys fs thin' steps root ha D V hd hv).2
  have fair := (maintain Z hw sys fs thin' steps ha D V hd hv).2.2
  apply cluster Z hw rows sys hd hv vis book _ fn start fair
  refine (cat y).mpr ⟨⟨fn.1,fn.2.1,?_⟩,⟨R,fr,dr⟩,fit⟩
  intro k hk
  obtain_dep ⟨p,hp,kp'⟩ := fn.2.2 k hk
  exact ⟨p,((vis p).mp hp).2.1,kp'⟩

include family in
theoremₛ row_dense : Dense_set_d M D V D U := by
  obtain_dep ⟨h,hh⟩ := inhabited Z family
  obtain_dep ⟨_,_,_,cat,book,root,steps⟩ := along h hh
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  exact visible_dense Z rows sys hd hv vis
    (prepared Z hw sys fs (trials_thin Z hw rows paint cat book) steps root ha D V hd hv).1

include family in
theoremₛ row_knaster (palette : Palette_d M δ P Y C) (target : Target_d pairs w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (size : card Y μ) :
    Knaster_d pairs w κ D V U := by
  have eu p hp := ((vis p).mp hp).2.1
  exact knaster Z hw target inf lt size (sys.stages _ _ _ hd hv).order
    (fun p hp => ((vis _).mp hp).1) family
    (fun p hp => finite_rows Z hw rows paint p (eu p hp))
    (fun p hp => colored Z rows palette paint p (eu p hp))
    (row_limits Z hw sys fs rows paint along hd hv vis)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
