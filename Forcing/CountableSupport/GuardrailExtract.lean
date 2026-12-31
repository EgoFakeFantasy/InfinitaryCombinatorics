import GuardrailTrial
import GuardrailFair
import GuardrailDisplay

/-! Turn the finite intersection property into cluster points in the actual iterated order. -/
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
variable (M : Structure.{u}) in
set_predicate Visible_d / visible_m (b t E D V U) in M :=
  ⟪∀ p, p ∈ U ↔ p ∈ D ∧ p ∈ E ∧ Exact_d(b,t,D,V,p)⟫

include Z in
theoremₛ visible (b t E D V : M.Domain) : ∃ U, Visible_d M b t E D V U := by
  obtainₛ U,cut := ⟪p ∈ D | p ∈ E ∧ Exact_d(b,t,D,V,p)⟫
  exact ⟨U,cut⟩

theoremₛ visible_dense (rows : Rows_d pairs w b P δ E)
    (sys : Row_system_d pairs δ F G b) (hd : ent α D F) (hv : ent α V G)
    (defn : Visible_d M b t E D V U) (display : Display_d pairs w b t P D V) :
    Dense_set_d M D V D U := by
  refine ⟨fun p hp => ⟨((defn p).mp hp).1,nz Z ((defn p).mp hp).1⟩,fun x hx _ => ?_⟩
  obtain_dep ⟨p,hp,px,pure',ex⟩ := display x hx
  have row := (sys.stages _ _ _ hd hv).rows p hp
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  have wide : Row_d M δ p := ⟨row.graph,row.functional,
    fun i s is' => sys.conditions.1.transitive α ha i (row.domain _ _ is')⟩
  exact ⟨p,⟨hp,nz Z hp,px⟩,(defn p).mpr ⟨hp,(rows p).mpr ⟨wide,pure'⟩,ex⟩⟩

theoremₛ cluster (hw : M.IsOmega w) (rows : Rows_d pairs w b P δ E)
    (sys : Row_system_d pairs δ F G b) (hd : ent α D F) (hv : ent α V G)
    (defn : Visible_d M b t E D V U)
    (book : Sheets_d M w b P δ X J) (hy : M.mem y X) (fn : func y w U)
    (start : Starts_d M α b t P D V X K) (fair : Fair_d pairs w α b t P D V X K J) :
    Cluster_d M w D V y := by
  obtain_dep ⟨p,hp,cover⟩ := start y hy
  obtainₛ A,one := ⟪{y}⟫
  obtainₛ O,emp := ⟪∅[M]⟫
  have fa : fin w A := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw emp)
    (fun x => (one x).trans ⟨Or.inr,fun h => h.elim (fun hx => (emp x hx).elim) id⟩)
  have st := sys.stages _ _ _ hd hv
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  refine ⟨p,hp,?_⟩
  intro r hr rp n hn
  obtain_dep ⟨k,hk,nk,q,hq,qr,hit⟩ := fair A (fun x hx => ((one x).mp hx).symm ▸ hy) fa r hr
    (fun x hx => ((one x).mp hx).symm ▸ cover_down st.order hp hr rp cover) n hn
  obtain_dep ⟨v,hv',kv⟩ := fn.2.2 k hk
  obtain ⟨vd,ve,ex⟩ := (defn v).mp hv'
  obtain_dep ⟨a,tag⟩ := (pairs).total y k
  refine ⟨k,hk,nk,v,kv,q,⟨hq,nz Z hq,qr⟩,ex q hq ?_⟩
  intro i s is' z cz u hu su
  have hi := (st.rows v vd).domain _ _ is'
  obtain_dep ⟨c,hc,cs⟩ := label Z ((rows v).mp ve).2 is'
  have same := check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b z c s cz cs
  subst c
  obtain_dep ⟨S,sect,sheet⟩ := book i (sys.conditions.1.transitive α ha i hi)
  exact hit y ((one y).mpr rfl) a tag i hi z hc
    ((sect a z).mpr ((sheet a z).mpr ⟨hc,y,hy,k,hk,tag,v,s,kv,is',cz⟩)) u hu su

end Guardrail
end InfinitaryCombinatorics.CountableSupport
