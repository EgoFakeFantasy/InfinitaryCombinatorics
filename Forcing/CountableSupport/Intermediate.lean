import CountableSupport
import YesMetaZFC.Model.Forcing.Stage.Extension

/-! Comparing the actual intermediate and final extensions. The injection
is determined on every name, independently of the real we want to read. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {B R D V : M.Domain} {U : M.Domain → Prop}
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- The image is transitive. There is no elementarity assumption. -/
structure PrefixMap (B R D V : M.Domain) (U : M.Domain → Prop)
    (j : (earlier).Domain → (later).Domain) : Prop where
  generic : Generic_d M B R B (fun p => M.mem p B ∧ U p)
  zfc : (earlier).Models ZFC
  injective : Function.Injective j
  full : ∀ a y, y ∈ j a ↔ ∃ c, c ∈ a ∧ j c = y
  names : ∀ a s, Qval_d M B R B (fun p => M.mem p B ∧ U p) s a →
    Qval_d M D V D U s (j a)

theorem PrefixMap.unique {j k} (h : PrefixMap Z B R D V U j) (g : PrefixMap Z B R D V U k) :
    j = k := by
  funext a
  obtain_dep ⟨s, _, val⟩ := value_name_l (M := M) (B := B) (R := R) (z := B)
    (U := fun p => M.mem p B ∧ U p) a
  exact qval_unique_l (h.names a s val) (g.names a s val)

/-- Upstream stage transport for the identity graph on a row prefix.
This works at any pair of linked rows, without a properness hypothesis. -/
theorem prefix_model {α} (O : Cond_order_d M B R B) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M D V D U) :
    ∃ j, PrefixMap Z B R D V U j := by
  obtain_dep ⟨f, graph, reg⟩ := row_link_embed_l zf link
  have maps := stage_extension_l O L zf reg gen (reg.pull_inhabited_l O zf gen)
  rw [pull_eq graph U] at maps
  obtain_dep ⟨j, vals, full, inj⟩ := maps
  have cut := prefix_generic Z O L link gen
  exact ⟨j, cut, preserves_zfc_l O Z cut, inj, full,
    fun a s val => vals a s s val (nmap_identity_l zf graph (qval_name_l val))⟩

/-- A prefix object is a real exactly when its image is a real, for the
two models' own natural numbers, including nonstandard ones. -/
theorem PrefixMap.real_iff {j} (h : PrefixMap Z B R D V U j)
    (L : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    {w : (earlier).Domain} {v : (later).Domain} (hw : (earlier).IsOmega w)
    (hv : (later).IsOmega v) (Y : (earlier).Domain) :
    (later).MemberSubset (j Y) v ↔ (earlier).MemberSubset Y w := by
  have ez := preserves_zf_l L zf gen
  have hj := image_omega_l (hEN := ez.1) j h.injective h.full (ZFC.models_zf_l h.zfc)
    (internal_foundation_l L zf gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ez) T (j w))
  have eq := ez.1.eq_of_same_members v (j w) (fun i => ⟨hv.2 _ hj.1 i, hj.2 _ hv.1 i⟩)
  rw [eq]
  constructor
  · intro sub y hy
    obtain ⟨x, hx, same⟩ := (h.full w (j y)).mp (sub _ ((h.full Y _).mpr ⟨y, hy, rfl⟩))
    exact h.injective same ▸ hx
  · intro sub y hy
    obtain ⟨x, hx, eqx⟩ := (h.full Y y).mp hy
    exact (h.full w y).mpr ⟨x, sub x hx, eqx⟩

/-- The images are nested. The map from the shorter extension to the
longer one commutes with both inclusions into the last extension. -/
theorem PrefixMap.factor {α C S j k}
    (h : PrefixMap Z B R D V U j) (g : PrefixMap Z C S D V U k)
    (link : Row_link_d pairs α B R C S) :
    ∃ i, (∀ a, k (i a) = j a) ∧ Function.Injective i ∧
      (∀ a y, y ∈ i a ↔ ∃ c, c ∈ a ∧ i c = y) ∧
      ∀ a s, Qval_d M B R B (fun p => M.mem p B ∧ U p) s a →
        Qval_d M C S C (fun p => M.mem p C ∧ U p) s (i a) := by
  have nested (a : (earlier).Domain) : ∃ y, k y = j a := by
    obtain_dep ⟨s, ns, val⟩ := value_name_l (M := M) (B := B) (R := R) (z := B)
      (U := fun p => M.mem p B ∧ U p) a
    obtain_dep ⟨y, vy⟩ := name_value_l (R := S) (z := C)
      (U := fun p => M.mem p C ∧ U p) (row_name_l link ns)
    exact ⟨y, qval_unique_l (g.names y s vy) (h.names a s val)⟩
  obtain_dep ⟨i, comm⟩ := Classical.axiomOfChoice nested
  refine ⟨i, comm, fun _ _ eq => h.injective (by rw [← comm, ← comm, eq]), ?_, ?_⟩
  · intro a y
    have reflect : k y ∈ k (i a) ↔ y ∈ i a := image_member_l k g.injective g.full
    rw [← reflect, comm, h.full]
    exact ⟨fun ⟨c, hc, eq⟩ => ⟨c, hc, g.injective ((comm c).trans eq)⟩,
      fun ⟨c, hc, eq⟩ => ⟨c, hc, (comm c).symm.trans (congrArg k eq)⟩⟩
  · intro a s val
    obtain_dep ⟨y, vy⟩ := name_value_l (R := S) (z := C)
      (U := fun p => M.mem p C ∧ U p) (row_name_l link (qval_name_l val))
    have eq := g.injective ((qval_unique_l (g.names y s vy) (h.names a s val)).trans (comm a).symm)
    exact eq ▸ vy

/-- The reals of the last extension are exactly the union of the images
of the reals of the strict prefix extensions. Each map is unique for
its prefix and respects the interpretation of all names there. -/
theorem Reads.union_of_prefixes {δ ω γ F G b}
    (read : Reads Z ω γ F G b D V U) (sys : Row_system_d pairs δ F G b)
    (ord : M.IsOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V G)
    (gen : Generic_d M D V D U) (X : (later).Domain) (v : (later).Domain)
    (nat : (later).IsOmega v) :
    (later).MemberSubset X v ↔ ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
      ∃ j, PrefixMap Z B R D V U j ∧ ∃ w Y, (earlier).IsOmega w ∧
        (earlier).MemberSubset Y w ∧ j Y = X := by
  have L := (sys.stages γ D V hd hv).order
  constructor
  · intro sub
    obtain_dep ⟨ez, e, _, _, omega, readX⟩ := read
    have eq := ez.1.eq_of_same_members v (e ω)
      (fun i => ⟨nat.2 _ omega.1 i, omega.2 _ nat.1 i⟩)
    obtain_dep ⟨α, B, R, r, ha, hB, hR, _, nr, val⟩ := readX X (eq ▸ sub)
    have link := sys.links α γ B R D V hB hR hd hv (ord.transitive.memberSubset ha)
    obtain_dep ⟨j, map⟩ := prefix_model Z (sys.stages α B R hB hR).order L link gen
    obtain_dep ⟨w, hw⟩ := ZF.exists_omega (ZFC.models_zf_l map.zfc)
    obtain_dep ⟨Y, valY⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nr
    have same := qval_unique_l (map.names Y r valY) val
    exact ⟨α, B, R, ha, hB, hR, j, map, w, Y, hw,
      (PrefixMap.real_iff Z map L gen hw nat Y).mp (same.symm ▸ sub), same⟩
  · rintro ⟨α, B, R, _, _, _, j, map, w, Y, hw, sub, rfl⟩
    exact (PrefixMap.real_iff Z map L gen hw nat Y).mpr sub

end InfinitaryCombinatorics.CountableSupport
