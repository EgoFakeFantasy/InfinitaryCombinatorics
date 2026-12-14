import Intermediate
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Recovery
import CanonicalNames

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {α t B R b A T W C S D V F : M.Domain} {U : M.Domain → Prop}

theorem repr_reg (L : Cond_order_d M D V D)
    (bij : M.IsSetBijectionFromTo pairs F C D)
    (ord : ∀ c d p q, Entry_d M c p F → Entry_d M d q F →
      (Entry_d M p q V ↔ Entry_d M c d S)) :
    Reg_map_d M C S C D V D F := by
  have fn := bij.1.1
  have ne {x y} (hx : M.mem x y) : x ≠ y := fun eq => KP.mem_irrefl_d kp y (eq ▸ hx)
  refine ⟨?_, ?_, fun p q x y px qy => (ord p q x y px qy).mpr, ?_, ?_⟩
  · intro p hp _
    obtain_dep ⟨x, _, px⟩ := fn.2.2 p hp
    exact ⟨x, px⟩
  · intro p x px
    have hp := fn.input_mem_of_pairMember px
    have hx := fn.output_mem_of_pairMember px
    exact ⟨hp, ne hp, hx, ne hx⟩
  · rintro p q x y px qy ⟨v, hv, vy⟩
    obtain_dep ⟨r, hr, rv⟩ := bij.2 v hv.1
    exact ⟨r, ⟨hr, ne hr, (ord r p v x rv px).mp hv.2.2⟩, (ord r q v y rv qy).mp vy⟩
  · intro x hx _ _ _ _ _
    obtain_dep ⟨r, hr, rx⟩ := bij.2 x hx
    refine ⟨r, hr, ne hr, fun q y qy qr => ?_⟩
    have hy := fn.output_mem_of_pairMember qy
    exact ⟨y, ⟨hy, ne hy, (ord q r y x qy rx).mpr qr⟩, L.refl y hy⟩

/-- Pull a row generic back to its uncompressed two-step representation. -/
theorem repr_generic (O : Cond_order_d M C S C) (L : Cond_order_d M D V D)
    (bij : M.IsSetBijectionFromTo pairs F C D)
    (ord : ∀ c d p q, Entry_d M c p F → Entry_d M d q F →
      (Entry_d M p q V ↔ Entry_d M c d S)) (gen : Generic_d M D V D U) :
    Generic_d M C S C (Pull_generic_d M F U) := by
  obtain_dep ⟨x, hx⟩ := gen.inhabited
  obtain_dep ⟨p, _, hp⟩ := bij.2 x (gen.proper x hx).1
  exact reg_generic_l O L zf (repr_reg Z L bij ord) gen ⟨p, x, hp, hx⟩

/-- Omitting top coordinates in the row code has no effect on the first
generic. Every earlier condition is itself a row of the longer forcing. -/
theorem first_eq (O : Cond_order_d M B R B)
    (link : Row_link_d pairs α B R D V) (step : Two_step_d M B R B b A T W C S)
    (bij : M.IsSetBijectionFromTo pairs F C D)
    (edge : ∀ c q, Entry_d M c q F ↔ M.mem c C ∧ Row_code_d M α t c q)
    (gen : Generic_d M D V D U) :
    First_generic_d M B R (Pull_generic_d M F U) = fun p => M.mem p B ∧ U p := by
  have rest {c q p s} (cq : Entry_d M c q F) (cp : KPair_d M c p s) :
      M.mem p B ∧ M.IsRestrictionOf pairs p q α := by
    obtain_dep ⟨hc, r, u, cr, app⟩ := (edge c q).mp cq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M cp cr
    have hp := ((two_step_mem_l step cp).mp hc).2.1.1
    exact ⟨hp, (link.rows p hp).graph,
      row_append_prefix_l (KP.mem_irrefl_d kp α) (link.rows p hp) app⟩
  funext r
  apply propext
  constructor
  · rintro ⟨hr, c, p, s, ⟨q, cq, hq⟩, cp, pr⟩
    obtain ⟨hp, res⟩ := rest cq cp
    have up := gen.upward q p hq (link.mem p hp) (link.below q p (gen.proper q hq).1 res)
    exact ⟨hr, gen.upward p r up (link.mem r hr) ((link.order p r hp hr).mpr pr)⟩
  · rintro ⟨hr, ur⟩
    obtain_dep ⟨c, _, cr⟩ := bij.2 r (link.mem r hr)
    obtain_dep ⟨_, p, s, cp, _⟩ := (edge c r).mp cr
    have row := link.rows r hr
    have self : M.IsRestrictionOf pairs r r α :=
      ⟨row.graph, fun i v => ⟨fun h => ⟨row.domain i v h, h⟩, And.right⟩⟩
    have eq := (rest cr cp).2.eq Z.1 self
    exact ⟨hr, c, p, s, ⟨r, cr, ur⟩, cp, eq.symm ▸ O.refl r hr⟩

variable (M : Structure.{u}) in
set_predicate Coordinate_d / coordinate_m (F s x) in M :=
  ⟪∃ c p, entry_sat_l(c, x, F) ∧ kpair_sat_l(c, p, s)⟫

variable (M : Structure.{u}) in
set_predicate Above_d / above_m (Y J q) in M :=
  ⟪∃ y ∈ Y, entry_sat_l(y, q, J)⟫

local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- The second generic is a set of the row extension. First name the
second coordinates, then close their values upwards in the image order. -/
theorem second_set (L : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (step : Two_step_d M B R B b A T W C S)
    (bij : M.IsSetBijectionFromTo pairs F C D) (gen : Generic_d M D V D U)
    {j} (map : PrefixMap Z B R D V U j) (Q J : (earlier).Domain) :
    ∃ H, (later).MemberSubset H (j Q) ∧ ∀ q, j q ∈ H ↔
      Second_generic_d M zf B R B cut (Pull_generic_d M F U) Q J q := by
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ coordinate_m (.bound 2) (.bound 1) .newest }
  have read s x : φ.denote ρ s x ↔ Coordinate_d M F s x :=
    readₛ coordinate_sat_l M Z.1 ((ρ.push s).push x) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨r, nr, _, graph⟩ := name_comp_l M zf φ ρ D W
    (fun s hs => row_name_l link ⟨W, hs, step.closed⟩)
  obtain_dep ⟨Y, val⟩ := name_value_l (R := V) (z := D) (U := U) nr
  have ez := preserves_zf_l L zf gen
  let η := ((Definable.nilEnv Y).push Y).push (j J)
  let ψ : UnarySchema 2 := { code := closedₛ above_m (.bound 2) (.bound 1) .newest }
  have order q : ψ.denote η q ↔ Above_d (later) Y (j J) q :=
    readₛ above_sat_l (later) ez.1 (η.push q) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H, spec⟩ := ZF.separation_exists_d ez ψ η (j Q)
  have edge := image_entry_iff_l j map.injective map.full
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l map.zfc))) ez.1
  refine ⟨H, fun x hx => ((spec x).mp hx).1, fun q => ?_⟩
  constructor
  · intro h
    obtain ⟨hq, above⟩ := (spec _).mp h
    obtain_dep ⟨y, hy, yq⟩ := (order _).mp above
    obtain_dep ⟨s, x, sx, ux, sy⟩ := (qval_mem_l L zf gen val).mp hy
    obtain_dep ⟨hs, _, row⟩ := (graph s x).mp sx
    obtain_dep ⟨c, p, cx, cp⟩ := (read s x).mp row
    have ns : Name_d M B s := ⟨W, hs, step.closed⟩
    obtain_dep ⟨a, sa⟩ := name_value_l (R := R) (z := B) (U := cut) ns
    have same := qval_unique_l (map.names _ _ sa) sy
    subst y
    exact ⟨(image_member_l j map.injective map.full).mp hq, c, p, s, a, ⟨x, cx, ux⟩,
      cp, sa, (edge _ _ _).mpr yq⟩
  · rintro ⟨hq, c, p, s, a, ⟨x, cx, ux⟩, cp, sa, aq⟩
    have hs := ((two_step_mem_l step cp).mp (bij.1.1.input_mem_of_pairMember cx)).1
    have sx := (graph s x).mpr ⟨hs, (gen.proper x ux).1, (read s x).mpr ⟨c, p, cx, cp⟩⟩
    exact (spec _).mpr ⟨(image_member_l j map.injective map.full).mpr hq, (order _).mpr
      ⟨j a, (qval_mem_l L zf gen val).mpr ⟨s, x, sx, ux, map.names _ _ sa⟩, (edge _ _ _).mp aq⟩⟩

/-- A successor link gives a genuine generic for the interpreted order
over the earlier model, represented *inside* the successor extension. -/
theorem successor_generic (O : Cond_order_d M B R B) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (step : Row_next_d M α B R b A T t D V)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    (gen : Generic_d M D V D U) {j} (map : PrefixMap Z B R D V U j)
    {Q J : (earlier).Domain} (va : Qval_d M B R B cut A Q) (vt : Qval_d M B R B cut T J) :
    ∃ H, (later).MemberSubset H (j Q) ∧ Generic_d (earlier) Q J Q (fun q => j q ∈ H) := by
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  obtain_dep ⟨F, bij, edge, ord⟩ := row_repr_map_l zf two link.rows repr
  have order := row_repr_order_l zf two link.rows repr L
  have pulled := repr_generic Z order L bij ord gen
  have recover (G : M.Domain → Prop) (eq : First_generic_d M B R (Pull_generic_d M F U) = G) :
      ∀ Q J, Qval_d M B R B G A Q → Qval_d M B R B G T J →
        Generic_d (extension_l M zf B R B G) Q J Q
          (Second_generic_d M zf B R B G (Pull_generic_d M F U) Q J) := by
    subst G
    exact fun _ _ hQ hJ => two_step_second_l O zf two order pre pulled hQ hJ
  obtain_dep ⟨H, sub, mem⟩ := second_set Z L link two bij gen map Q J
  refine ⟨H, sub, ?_⟩
  rw [show (fun q => j q ∈ H) = _ from funext (fun q => propext (mem q))]
  exact recover _ (first_eq Z O link two bij edge gen) Q J va vt

end InfinitaryCombinatorics.CountableSupport
