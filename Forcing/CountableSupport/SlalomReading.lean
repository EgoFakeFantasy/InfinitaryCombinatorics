import SlalomTable
import RequestDensity
import BoundPrediction
import SlalomPrefix

/-! The internal table criterion implies the full extension statement. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {a u v X A Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Read a name for an arbitrary function of the extension, first
meeting the dense set of slalom witnesses, then one dense set for each
coordinate. The bound itself is required to come from the old test. -/
theoremₛ captured_of_tables (hw : M.IsOmega ω) (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (gb : U b) (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (family : Tests_d pairs ω X)
    (tables : ∀ a W, Test_d pairs ω a W → Captures M ω a W D V) :
    Captured_d (pairing ez) (e ω) (e X) := by
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  intro A W entry f hf lt
  obtain_dep ⟨a,Y,test,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj all entry
  have h := (family a Y).mp test
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) f
  obtain_dep ⟨J,table,meaning⟩ := Bounding.name_table Z O ω b t
  have original := meaning U gen gb ez e chk all inj f val hf
  obtain_dep ⟨H,T,safe,pull⟩ := clip Z hw h.1 table
  have sound q (uq : U q) i x (m : Mark_d M H i x q) :
      Entry_d (later) (e i) (e x) f := by
    obtain_dep ⟨y,iy,eq⟩ := pull q i x m
    have actual := original q uq i y iy
    have hi := mem.mp (hf.input_mem_of_pairMember actual)
    obtain_dep ⟨d,_,id⟩ := h.1.1.2.2 i hi
    have yd := mem.mp (lt _ _ _ actual ((edge i d a).mp id))
    exact (eq d id yd).symm ▸ actual
  let η := (((((Definable.nilEnv H).push ω).push Y).push D).push V).push H
  let φ : UnarySchema 5 := {
    code := closedₛ controlled_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q : φ.denote η q ↔ Controlled_d M ω Y D V H q :=
    readₛ controlled_sat_l M Z.1 (η.push q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,uq,g,hg,controls⟩ := generic_pick_l zf gen ⟨5,φ,η,read⟩ gb (by
    intro p hp
    obtain_dep ⟨q,hq,qp,good⟩ := tables a Y h H T safe p hp.1
    exact ⟨q,⟨hq,fun h => KP.mem_irrefl_d kp D (h ▸ hq),qp⟩,good⟩)
  refine ⟨e g,mem.mpr hg,?_⟩
  intro p hp
  obtain_dep ⟨j,x,jx⟩ := hf.1.1 p hp
  have hit : Entry_d (later) j x f := ⟨p,jx,hp⟩
  obtain ⟨i,hi,rfl⟩ := (all ω j).mp (hf.input_mem_of_pairMember hit)
  let ρ := (((Definable.nilEnv H).push H).push i).push g
  let ψ : UnarySchema 3 := { code := closedₛ capped_m (.bound 3) (.bound 2) .newest (.bound 1) }
  have cap t : ψ.denote ρ t ↔ Capped_d M H i t g :=
    readₛ capped_sat_l M Z.1 (ρ.push t) (.bound 3) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨s,us,c,ic,m⟩ := generic_pick_l zf gen ⟨3,ψ,ρ,cap⟩ uq (by
    intro r hr
    obtain_dep ⟨s,hs,sr,v⟩ := controls i hi r hr.1 hr.2.2
    exact ⟨s,⟨hs,fun h => KP.mem_irrefl_d kp D (h ▸ hs),sr⟩,v⟩)
  have eq := hf.1.2 _ _ _ (sound s us i c m) hit
  obtain_dep ⟨q,iq,hq⟩ := (edge i c g).mp ic
  exact kpair_unique_l (later) ez.1 (eq ▸ iq) jx ▸ hq

end Narrow

end InfinitaryCombinatorics.CountableSupport
