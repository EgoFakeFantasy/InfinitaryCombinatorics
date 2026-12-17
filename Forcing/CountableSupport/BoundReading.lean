import BoundTable

/-! From internal bounding tables to arbitrary Baire functions of the quotient. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

variable (M : Structure.{u}) in
set_predicate Controlled_d / controlled_m (ω W D V H q) in M :=
  ⟪∃ g ∈ W, controls_sat_l(ω,D,V,H,g,q)⟫

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- The name of an arbitrary function in this particular extension
receives a single old pointwise strict upper bound. -/
theoremₛ cofinal_of_bounds (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (gb : U b) (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (family : ∀ g, M.mem g W → M.IsSetFunctionFromTo pairs g ω ω)
    (bounds : Bounds M ω W D V) : Cofinal_d (pairing ez) (e ω) (e W) := by
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  have fg g (hg : M.mem g W) :
      (later).IsSetFunctionFromTo (pairing ez) (e g) (e ω) (e ω) :=
    image_function_l e inj all (family g hg)
  constructor
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := (all W g).mp hg
    exact fg a ha
  intro f hf
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) f
  obtain_dep ⟨H,T,meaning⟩ := name_table Z O ω b t
  have sound := meaning U gen gb ez e chk all inj f val hf
  let η := (((((Definable.nilEnv H).push ω).push W).push D).push V).push H
  let φ : UnarySchema 5 := {
    code := closedₛ controlled_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q : φ.denote η q ↔ Controlled_d M ω W D V H q :=
    readₛ controlled_sat_l M Z.1 (η.push q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,uq,g,hg,controls⟩ := generic_pick_l zf gen ⟨5,φ,η,read⟩ gb (by
    intro p hp
    obtain_dep ⟨q,hq,qp,good⟩ := bounds H T p hp.1
    exact ⟨q,⟨hq,fun h => KP.mem_irrefl_d kp D (h ▸ hq),qp⟩,good⟩)
  refine ⟨e g,mem.mpr hg,?_⟩
  intro j x y jx jy
  obtain ⟨i,hi,rfl⟩ := (all ω j).mp (hf.input_mem_of_pairMember jx)
  let ρ := (((Definable.nilEnv H).push H).push i).push g
  let ψ : UnarySchema 3 := { code := closedₛ capped_m (.bound 3) (.bound 2) .newest (.bound 1) }
  have cap t : ψ.denote ρ t ↔ Capped_d M H i t g :=
    readₛ capped_sat_l M Z.1 (ρ.push t) (.bound 3) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨s,us,a,c,ic,ac,m⟩ := generic_pick_l zf gen ⟨3,ψ,ρ,cap⟩ uq (by
    intro r hr
    obtain_dep ⟨s,hs,sr,v⟩ := controls i hi r hr.1 hr.2.2
    exact ⟨s,⟨hs,fun h => KP.mem_irrefl_d kp D (h ▸ hs),sr⟩,v⟩)
  have eqx := hf.1.2 _ _ _ (sound s us i a m) jx
  have eqy := (fg g hg).1.2 _ _ _ ((image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 i c g).mp ic) jy
  exact eqx ▸ eqy ▸ mem.mpr ac

/-- A pointwise cofinal family from an earlier extension stays cofinal
if the current step bounds by *all* functions of that extension. -/
theoremₛ preserve (hw : M.IsOmega ω) (O : Cond_order_d M D V D)
    (gen : Generic_d M D V D U) (gb : U b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (cof : Cofinal_d pairs ω W)
    (bounds : ∀ X, M.IsFunctionSpace pairs X ω ω → Bounds M ω X D V) :
    Cofinal_d (pairing ez) (e ω) (e W) := by
  obtain_dep ⟨X,space⟩ := ZF.exists_functionSpace zf pairs ω ω
  have step := cofinal_of_bounds Z O gen gb ez e chk all inj
    (fun g => (space g).mp) (bounds X space)
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l O zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  have old : ∀ g, g ∈ e W → (later).IsSetFunctionFromTo (pairing ez) g (e ω) (e ω) := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := (all W g).mp hg
    exact image_function_l e inj all (cof.1 a ha)
  refine ⟨old,?_⟩
  intro f hf
  obtain_dep ⟨g,hg,fg⟩ := step.2 f hf
  obtain ⟨a,ha,rfl⟩ := (all X g).mp hg
  obtain_dep ⟨c,hc,ac⟩ := cof.2 a ((space a).mp ha)
  have ec := (image_member_l e inj all).mpr hc
  exact ⟨e c,ec,lt_trans ez nat hf (step.1 _ hg) (old _ ec) fg
    ((lt_image Z ez e inj all ((space a).mp ha) (cof.1 c hc)).mpr ac)⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
