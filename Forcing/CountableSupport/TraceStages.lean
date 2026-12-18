import TraceLocalTables
import ReflectRow

/-! The two supports of a positive incidence and their common prefix. -/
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

variable (M : Structure.{u}) in
set_predicate Marked_d / marked_m (w F C G T i X α) in M :=
  ⟪∃ B, entry_sat_l(α,B,F) ∧ seen_sat_l(w,C,G,T,B,i,X)⟫

theorem carriers (sys : Row_system_d pairs δ F K b) (org : M.IsOrdinal γ)
    (ha : M.mem α γ) (hb : Entry_d M α B F) (hd : Entry_d M γ D F) :
    M.MemberSubset B D := by
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 α).mp ((sys.conditions.2.2 α).mpr ⟨B,hb⟩)
  obtain_dep ⟨S,hs⟩ := (sys.relations.2.2 γ).mp ((sys.conditions.2.2 γ).mpr ⟨D,hd⟩)
  exact (sys.links α γ B R D S hb hr hd hs (org.transitive.memberSubset ha)).mem

/-- Take one strict prefix that sees both the table and its tag.
They need not first appear in the same row. -/
theorem joint_row (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F) (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (ha : M.mem α γ) (hb : Entry_d M α B F) (hp : M.mem p D) :
    ∃ β L, M.mem β γ ∧ Entry_d M β L F ∧ M.MemberSubset B L ∧ M.mem p L := by
  obtain_dep ⟨β,L,hβ,hl,pl⟩ := row_early Z sys supp lim.1.1 hd hv (by
    intro Y sub cnt
    obtain_dep ⟨z,hz,cut⟩ := (lim.2 Y sub cnt).exists_bound
    obtain_dep ⟨t,ht,zt⟩ := lim.1.2.2 z hz
    exact ⟨t,ht,fun i hi => (cut i hi).elim (fun eq => eq.symm ▸ zt)
      (fun iz => (lim.1.1.mem ht).transitive z zt i iz)⟩) hp
  rcases lim.1.1.wellOrder.linear.compare α ha β hβ with eq | lt | gt
  · have same := Z.1.eq_of_same_members α β eq
    subst β
    have eq := sys.conditions.2.1.2 α L B hl hb
    exact ⟨α,B,ha,hb,fun _ h => h,eq ▸ pl⟩
  · exact ⟨β,L,hβ,hl,carriers Z sys (lim.1.1.mem hβ) lt hb hl,pl⟩
  exact ⟨α,B,ha,hb,fun _ h => h,carriers Z sys (lim.1.1.mem ha) gt hl hb p pl⟩

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

theorem marked_at (sys : Row_system_d pairs δ F K b)
    (e : M.Domain → (later).Domain)
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (ez : (later).Models ZFC) (hb : Entry_d M α B F)
    {w' C' G' T' i' X' : (later).Domain} :
    Marked_d (later) w' (e F) C' G' T' i' X' (e α) ↔
    Seen_d (later) w' C' G' T' (e B) i' X' := by
  constructor
  · rintro ⟨L',al,seen⟩
    obtain_dep ⟨a,L,hL,eq,rfl⟩ := (image_entries_l e full sys.conditions.2.1.1 _ _).mp al
    have aa := inj eq
    subst a
    exact sys.conditions.2.1.2 α L B hL hb ▸ seen
  intro seen
  exact ⟨e B,(image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp hb,seen⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
