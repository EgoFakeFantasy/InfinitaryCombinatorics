import BoundSerial
import CheckedZero

/-! The proper countable-support bounding theorem throughout the internal history. -/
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

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

/-- Countable-support preservation for a possibly varying proper
iteration. At a successor only the transfer at that step is required.
Induction covers all generics, even if the ordinal of rows is externally
ill-founded. -/
theoremₛ iteration {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (step : ∀ i j C S B R, M.SuccessorOf i j → Entry_d M j C F → Entry_d M j S K →
      Entry_d M i B F → Entry_d M i R K → ∀ G, Generic_d M B R B G →
      atRow C S (fun p => M.mem p C ∧ G p) → atRow B R G)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    atRow D V U := by
  have ord i B (hb : Entry_d M i B F) :=
    it.1.conditions.1.mem ((it.1.conditions.2.2 i).mpr ⟨B,hb⟩)
  have next i B R (hb : Entry_d M i B F) (hr : Entry_d M i R K)
      (ih : Miller.AllBefore Z Property ω W b F K i) G (g : Generic_d M B R B G) :
      atRow B R G := by
    have row := it.1.stages i B R hb hr
    have prev : Miller.Before Z Property ω W b F K G i := by
      intro j ji C S hc hs
      exact ih j ji C S hc hs _ (prefix_generic Z (it.1.stages j C S hc hs).order row.order
        (it.1.links j i C S B R hc hs hb hr ((ord i B hb).transitive.memberSubset ji)) g)
    rcases (ord i B hb).classify Z.1 with zero | ⟨j,_,h⟩ | lim
    · exact Miller.checked_zero Z Property cofinalFormula read zero row g (full Z hw space)
    · obtain_dep ⟨C,S,hc,hs⟩ := prefix_rows Z it.1 hb h.predecessor_mem
      exact step i j C S B R h hc hs hb hr G g (prev j h.predecessor_mem C S hc hs)
    by_cases cf : M.IsCofinality pairs ω i
    · have bound := countable_limit Z enum onto hw space rule pr it cf hb hr ih
      obtain_dep ⟨p,gp⟩ := g.inhabited
      have gb := g.upward p b gp row.base (row.top p (g.proper p gp).1)
      have ez := preserves_zfc_l row.order Z g
      obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf g gb
      exact ⟨ez,e,chk,cofinal_of_bounds Z row.order g gb ez e chk all inj (fun f => (space f).mp) bound⟩
    exact bounded_limit Z hw rule pr it (bounded_limit_of_not_omega Z hw lim cf) hb hr g
      (fun f => (space f).mp) prev
  apply next γ D V hd hv _ U gen
  exact Miller.checked_all_induction Z Property cofinalFormula read enum onto closed
    it.1 (ord γ D hd) hd hv (fun i _ => next i)

/-- Transfer from the entire ground space to any given pointwise
cofinal subfamily. In particular the subfamily need not be closed
under finite modifications. -/
theoremₛ cofinal_iteration (θ : UnarySchema 2) (spec : Definable.IsProper.{u} θ)
    (step : Step.{u} θ) {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (cof : Cofinal_d pairs ω W)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    atRow D V U := by
  obtain_dep ⟨X,space⟩ := ZF.exists_functionSpace zf pairs ω ω
  obtain ⟨rule,pr⟩ := rules Z hw (Definable.factor Z θ spec ρ)
  have kept := iteration Z enum onto hw space rule pr it
    (fun _ _ _ _ _ _ succ hc hs hb hr _ g => successor_row Z spec.toOrdered step hw it succ hc hs hb hr g)
    hd hv gen
  have row := it.1.stages γ D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
  have old := (checked_iff Z row.base ez e chk).mp kept
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  have family g (hg : M.mem g W) :
      (extension_l M zf D V D U).IsSetFunctionFromTo (pairing ez) (e g) (e ω) (e ω) :=
    image_function_l e inj all (cof.1 g hg)
  refine ⟨ez,e,chk,?_,?_⟩
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := (all W y).mp hy
    exact family g hg
  intro f hf
  obtain_dep ⟨y,hy,fy⟩ := old.2 f hf
  obtain ⟨a,ha,rfl⟩ := (all X y).mp hy
  obtain_dep ⟨g,hg,ag⟩ := cof.2 a ((space a).mp ha)
  exact ⟨e g,(image_member_l e inj all).mpr hg,lt_trans ez nat hf (old.1 _ hy) (family g hg) fy
    ((lt_image Z ez e inj all ((space a).mp ha) (cof.1 g hg)).mpr ag)⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
