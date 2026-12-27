import Formalizations.CHBracket.CohenBoard

/-!
# The continuum after adding the edge reals

We bound the new power set by counting nice names in the ground.
The old power set supplies the reverse inequality.

Haoxuan Ye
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

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U V W I D L T E Y₀ X₀ : S.Domain}


abbrev Board.ext (M : Board S w k c J B R) (g : S.Domain → Prop) :=
  extension_l S (ZFC.models_zf_l M.z) B R B g

structure View (M : Board S w k c J B R) (g : S.Domain → Prop) where
  gen : Generic_d S B R B g
  base : g M.o
  z : (M.ext g).Models ZFC
  e : S.Domain → (M.ext g).Domain
  check : ∀ a s, Check_d S M.o a s → Qval_d S B R B g s (e a)
  full : ∀ a y, y ∈ e a ↔ ∃ i, S.mem i a ∧ e i = y
  inj : Function.Injective e
  G : (M.ext g).Domain
  filter : ∀ y, y ∈ G ↔ ∃ p, g p ∧ e p = y
  nat : (M.ext g).IsOmega (e w)
  first : (M.ext g).IsHartogsNumber (pairing z) (e k) (e w)
  second : (M.ext g).IsCardinalSuccessor (pairing z) (e c) (e k)

theorem Board.view (M : Board S w k c J B R) {g : S.Domain → Prop}
    (gen : Generic_d S B R B g) : Nonempty (View M g) := by
  have z := ZFC.models_zf_l M.z
  have b : S.mem M.o B := (M.fn _).mpr (ZF.fn_empty_l (pairing M.z) z M.hw M.ho)
  obtain ⟨p,h⟩ := gen.inhabited
  have f := gen.upward p M.o h b
    ((M.le p M.o).mpr ⟨(gen.proper p h).1,b,fun x u => (M.ho x u).elim⟩)
  obtain ⟨e,check,full,inj⟩ := check_map_l M.order z gen f
  obtain ⟨G,filter,_⟩ := gen.value_set_l z M.order e
    (fun a => (gval_check_map_l M.order z gen f e check a (e a)).mpr rfl)
  obtain ⟨ez,nat,first,_,second,_⟩ :=
    ccc_preserves_omega12_l M.order M.z gen M.hw M.one M.two f M.ccc e inj full check
  exact ⟨⟨gen,f,ez,e,check,full,inj,G,filter,nat,first,second⟩⟩

variable {M : Board S w k c J B R} {g : S.Domain → Prop}
namespace View
variable (V : View M g)

theorem mem : V.e x ∈ V.e y ↔ S.mem x y := image_member_l V.e V.inj V.full

theorem entry : Entry_d (M.ext g) (V.e x) (V.e y) (V.e p) ↔ Entry_d S x y p :=
  (image_entry_iff_l V.e V.inj V.full
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l M.z))) V.z.1 x y p).symm

theorem in_filter : V.e p ∈ V.G ↔ g p := by
  refine (V.filter _).trans ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨q,f,e⟩
  exact V.inj e ▸ f

theorem power (h : S.IsPowerSetOf P w) (card : S.IsCardinalOf (pairing M.z) c P)
    {Q : (M.ext g).Domain} (u : (M.ext g).IsPowerSetOf Q (V.e w)) :
    (M.ext g).IsCardinalOf (pairing V.z) (V.e c) Q := by
  have z := ZFC.models_zf_l M.z
  have ez := ZFC.models_zf_l V.z
  have idw : S.IsInfiniteCardinal (pairing M.z) w w :=
    ⟨ZF.omega_cardinal_l _ z M.hw,ZF.exists_inclusionInjection z _ (fun _ => id)⟩
  have upper := ma_ccc_continuum_upper_l M.z M.order V.gen V.base M.hw idw M.inf M.ccc
    M.size h (card.2.symm z _) V.e V.inj V.full V.check u
  refine ⟨V.second.1,ZF.equinumerous_of_cardinalLessOrEqual ez _ ?_ upper⟩
  obtain ⟨f,hf⟩ := card.2
  have m : (M.ext g).IsSetInjectionFromTo (pairing V.z) (V.e f) (V.e c) (V.e P) :=
    image_injection_l V.e V.inj V.full hf.1
  apply le_comp ez ⟨_,m⟩
  apply ZF.exists_inclusionInjection ez
  intro y hy
  obtain ⟨a,hp,rfl⟩ := (V.full _ _).mp hy
  apply (u _).mpr
  intro i hi
  obtain ⟨b,ha,rfl⟩ := (V.full _ _).mp hi
  exact V.mem.mpr ((h a).mp hp _ ha)

theorem background (a : Background_d (pairing M.z) w k c P) :
    ∃ Q, Background_d (pairing V.z) (V.e w) (V.e k) (V.e c) Q := by
  have z := ZFC.models_zf_l V.z
  obtain ⟨Q,u⟩ := ZF.exists_powerSet z (V.e w)
  exact ⟨Q,V.nat,
    ⟨V.first.isCardinal z _,V.first.not_cardinalLessOrEqual (ZF.modelsKP z),
      fun i t => (V.first.2 i (V.first.1.mem t)).mp t⟩,
    ⟨V.second.1,V.second.2.1,fun _ t => ZF.cardinal_succ_bound_l _ z V.second t⟩,
    u,V.power a.2.2.2.1 a.2.2.2.2 u⟩

end View

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
