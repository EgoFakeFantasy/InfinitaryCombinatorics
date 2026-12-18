import TraceStages
import TraceDecisions

/-! Every positive incidence appears before the limit of uncountable cofinality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

/-- Read one name over a given check embedding. -/
theorem early_names (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω D V D) (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U₀)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a)) :
    ∀ X, (later).MemberSubset X (e ω) → ∃ α B R r, M.mem α γ ∧ Entry_d M α B F ∧
      Entry_d M α R K ∧ Name_d M B r ∧ Qval_d M D V D U₀ r X := by
  have count : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨_,f,check,_,_,_,read⟩ := read_with_cover Z hw count sys supp pr lim hd hv gen
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base ω
  have eq := qval_unique_l (chk ω s cs) (check ω s cs)
  intro X sub
  obtain_dep ⟨α,B,R,r,ha,hb,hr,_,nr,val⟩ := read X (eq ▸ sub)
  exact ⟨α,B,R,r,ha,hb,hr,nr,val⟩

variable (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
  (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
  (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
  (inj : Function.Injective e) {G' : (later).Domain}
  (filter : ∀ y, y ∈ G' ↔ ∃ p, U₀ p ∧ e p = y)
include ez chk full inj filter

/-- A positive incidence with a terminal real eventually has both
a code supported in the prefix and a local tag. -/
theorem eventually_marked (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω D V D) (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U₀)
    (prod : M.IsCartesianProduct pairs P ω D) (power : M.IsPowerSetOf C P)
    {i' X' : (later).Domain} (sub : (later).MemberSubset X' (e ω))
    (tag : ∀ H, H ∈ e C → Decode_d (later) (e ω) G' H X' →
      ∃ q, q ∈ G' ∧ Tag_d (later) (e T) i' H q) :
    ∃ a, a ∈ e γ ∧ Marked_d (later) (e ω) (e F) (e C) G' (e T) i' X' a := by
  obtain_dep ⟨α,B,R,r,ha,hb,hr,nr,val⟩ := early_names Z hw sys supp pr lim hd hv gen e chk X' sub
  have link := sys.links α γ B R D V hb hr hd hv (lim.1.1.transitive.memberSubset ha)
  have st := sys.stages α B R hb hr
  obtain_dep ⟨j',map⟩ := prefix_model Z st.order (sys.stages γ D V hd hv).order link gen
  obtain_dep ⟨H,hc,loc,read⟩ :=
    local_code Z ez e chk full inj filter st.order link st.base map prod power nr sub val
  obtain_dep ⟨q,hq,hit⟩ := tag H hc read
  obtain ⟨p,hp,rfl⟩ := (filter q).mp hq
  obtain_dep ⟨β,L,hβ,hl,bl,pl⟩ := joint_row Z sys supp lim hd hv ha hb (gen.proper p hp).1
  exact ⟨e β,(image_member_l e inj full).mpr hβ,(marked_at Z sys e full inj ez hl).mpr
    ⟨H,hc,local_mono loc ((subset_iff e inj full).mpr bl),read,
      e p,hq,(image_member_l e inj full).mpr pl,hit⟩⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
