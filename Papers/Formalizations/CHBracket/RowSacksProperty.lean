import Formalizations.CHBracket.RowLocalization
import Formalizations.CHBracket.PrefixStage

/-!
# The Sacks property for every row of the mixed iteration

We use both varying-factor preservation theorems in CountableSupport.
The countable enumeration is of the ambient ground model. It is not
an internal countability assumption on the iteration.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U
variable {W X Y : S.Domain}

theorem bounding (enum : ℕ → S.Domain) (onto : Function.Surjective enum)
    (space : S.IsFunctionSpace I W P.ω P.ω) (h : P.Row γ D V)
    (gen : Generic_d S D V D U) :
    Miller.CheckedAt P.z Bounding.Property P.ω W P.b D V U := by
  obtain ⟨r,p⟩ := proper_rule P.z P.hw P.X
  refine Bounding.iteration P.z enum onto P.hw space r p P.it ?_ h.1 h.2 gen
  intro i j C L B R s c l b a H g prev
  refine P.carry Bounding.Property Bounding.cofinalFormula Bounding.read ?_ s ⟨c,l⟩ ⟨b,a⟩ g prev
  intro N z η j G _ _ nat t k old
  exact ⟨t.order z,Factor.bound z nat t k old⟩

theorem laver (enum : ℕ → S.Domain) (onto : Function.Surjective enum)
    (family : Narrow.Tests_d I P.ω X) (h : P.Row γ D V)
    (gen : Generic_d S D V D U) :
    Miller.CheckedAt P.z Narrow.Property P.ω X P.b D V U := by
  obtain ⟨r,p⟩ := proper_rule P.z P.hw P.X
  refine Narrow.iteration P.z enum onto P.hw family r p P.it ?_ h.1 h.2 gen
  intro i j C L B R s c l b a H g prev
  refine P.carry Narrow.Property Narrow.formula Narrow.read ?_ s ⟨c,l⟩ ⟨b,a⟩ g prev
  intro N z η j G mono full nat t k old
  have O := t.order z
  have hb := t.base z k
  obtain ⟨e,chk,all,inj⟩ := check_map_l O (ZFC.models_zf_l z) k hb
  have ez := preserves_zfc_l O z k
  exact ⟨O,ez,e,chk,Narrow.compose P.z z j mono full P.hw nat family old ez e inj all
    (fun _ test => Factor.localize z nat t k ez e chk all inj test)⟩

theorem sacks_property (enum : ℕ → S.Domain) (onto : Function.Surjective enum)
    (stock : Narrow.Stock_d I P.ω Y) (h : P.Row γ D V)
    (gen : Generic_d S D V D U) {e} (m : P.Ground D V U e) :
    Narrow.Traces_d (pairing m.zfc) (e P.ω) (e Y) := by
  obtain ⟨W,space⟩ := ZF.exists_functionSpace (ZFC.models_zf_l P.z) I P.ω P.ω
  obtain ⟨X,family⟩ := Narrow.tests P.z P.ω
  have old := P.bounding enum onto space h gen
  have limited := P.laver enum onto family h gen
  have b := (P.stable h).1.base
  exact Narrow.traces P.z m.zfc e m.inj m.full space family stock
    ((Bounding.checked_iff P.z b m.zfc e m.checks).mp old)
    ((Narrow.checked_iff P.z b m.zfc e m.checks).mp limited)

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
namespace Stage
variable {A : Mixed M} (t : A.Stage i) {Z W : A.N.Domain}

theorem sacks_property (s : Narrow.Stock_d (pairing A.P.z) A.P.ω Y) :
    Narrow.Traces_d (pairing t.map.zfc) (t.e A.P.ω) (t.e Y) := by
  obtain ⟨f,g⟩ := A.count
  exact A.P.sacks_property f g s t.row t.pre.generic t.map

end Stage
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
