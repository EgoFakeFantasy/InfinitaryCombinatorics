import CheckedTable

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))

variable {ω X b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

variable (M : Structure.{u}) in
set_predicate Hit_d / hit_m (H G i) in M :=
  ⟪∃ p ∈ G, entry_sat_l(i, p, H)⟫

def Before (ω X b F K : M.Domain) (U : M.Domain → Prop) (γ : M.Domain) : Prop :=
  ∀ i, M.mem i γ → ∀ B R, Entry_d M i B F → Entry_d M i R K →
    CheckedAt Z P ω X b B R (fun p => M.mem p B ∧ U p)

include read in
/-- Induct on strict prefixes of a single generic extension. The final
model separates the rows where its generic misses the ground table of
positive decisions. No external well-foundedness assumption on γ. -/
theorem checked_induction (closed : φ.FreeClosed) (sys : Row_system_d pairs δ F K b)
    (ord : M.IsOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (gen : Generic_d M D V D U)
    (step : ∀ i, M.mem i γ → ∀ B R, Entry_d M i B F → Entry_d M i R K →
      Generic_d M B R B (fun p => M.mem p B ∧ U p) → Before Z P ω X b F K U i →
      CheckedAt Z P ω X b B R (fun p => M.mem p B ∧ U p)) :
    Before Z P ω X b F K U γ := by
  have last := sys.stages γ D V hd hv
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have gb := gen.upward p b gp last.base (last.top p (gen.proper p gp).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l last.order zf gen gb
  have ez := preserves_zfc_l last.order Z gen
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf last.base ω
  obtain_dep ⟨x, cx, _⟩ := zf_check_l M zf last.base X
  obtain_dep ⟨H, table⟩ := check_table Z φ closed F K w x γ D
  obtain_dep ⟨τ, name⟩ := gname_exists_l zf last.base
  obtain_dep ⟨G, gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf last.order gen name gv e chk
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  let η := ((Definable.nilEnv G).push (e H)).push G
  let ψ : UnarySchema 2 := { code := closedₛ hit_m (.bound 2) (.bound 1) .newest }
  have generic i (hi : M.mem i γ) B R (hb : Entry_d M i B F) (hr : Entry_d M i R K) :=
    prefix_generic Z (sys.stages i B R hb hr).order last.order
      (sys.links i γ B R D V hb hr hd hv (ord.transitive.memberSubset hi)) gen
  have law i (hi : M.mem i γ) B R (hb : Entry_d M i B F) (hr : Entry_d M i R K) :
      ψ.denote η (e i) ↔ CheckedAt Z P ω X b B R (fun p => M.mem p B ∧ U p) := by
    have row := sys.stages i B R hb hr
    have hit : ψ.denote η (e i) ↔ Hit_d (later) (e H) G (e i) :=
      readₛ hit_sat_l (later) ez.1 (η.push (e i)) (.bound 2) (.bound 1) .newest
    rw [hit, checked_truth Z P φ read closed row.order (generic i hi B R hb hr) ⟨row.base, gb⟩ cw cx]
    constructor
    · rintro ⟨q, gq, iq⟩
      obtain ⟨r, ur, rfl⟩ := (filter q).mp gq
      obtain_dep ⟨_, _, A, T, ha, ht, ar, forced⟩ := (table i r).mp ((edge i r H).mpr iq)
      have a := sys.conditions.2.1.2 i A B ha hb
      have t := sys.relations.2.1.2 i T R ht hr
      subst A T
      exact ⟨r, ⟨ar, ur⟩, forced⟩
    rintro ⟨r, ⟨ar, ur⟩, forced⟩
    exact ⟨e r, (filter _).mpr ⟨r, ur, rfl⟩, (edge i r H).mp ((table i r).mpr
      ⟨hi, (gen.proper r ur).1, B, R, hb, hr, ar, forced⟩)⟩
  intro a ha A T hA hT
  apply (law a ha A T hA hT).mp
  have ao := image_ordinal_l e inj full Z.1 (internal_foundation_l last.order zf gen) (ord.mem ha)
  apply ao.inductionWithin (ψ.denote η)
  · obtain_dep ⟨C, sep⟩ := ZF.separation_exists_d (ZFC.models_zf_l ez) ψ.neg η (e a)
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using sep i⟩
  intro y _ le ih
  obtain ⟨i, hi, rfl⟩ := (full γ y).mp (le.elim
    (fun eq => eq.symm ▸ (image_member_l e inj full).mpr ha)
    (fun h => (image_ordinal_l e inj full Z.1 (internal_foundation_l last.order zf gen) ord).transitive
      (e a) ((image_member_l e inj full).mpr ha) y h))
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hi
  apply (law i hi B R hb hr).mpr
  apply step i hi B R hb hr (generic i hi B R hb hr)
  intro j ji C S hc hs
  exact (law j (ord.transitive i hi j ji) C S hc hs).mp (ih (e j) ((image_member_l e inj full).mpr ji))

end Miller

end InfinitaryCombinatorics.CountableSupport
