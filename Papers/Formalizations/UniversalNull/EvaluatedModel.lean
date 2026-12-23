import Formalizations.UniversalNull.ReflectedConditions
import InfinitaryCombinatorics.Forcing.Boolean.ZFC

/-! Use the actual range of valuation of ground names. This range is
transitive and countable. Internal names can repeat values, so choose a
name above each value only for the proof of countability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open YesMetaZFC.Model.Forcing
variable {B : Type u} [CompleteBooleanAlgebra B] (G : ReflectedGround B)
    (U : G.M.Domain → Prop)

abbrev ReflectedGround.names :=
  name_domain_l G.M G.wellFounded (ground_setlike_l G.M) G.D G.someName

abbrev ReflectedGround.extension := ext_structure_l G.names U

theorem ReflectedGround.val_range (x : SG_set.{u+1}) :
    Ext_l G.names U x ↔ ∃ t, Val_d G.M G.D U t x :=
  ext_iff_l G.M G.wellFounded (ground_setlike_l G.M) G.D G.someName U x

theorem ReflectedGround.extension_countable : Countable (G.extension U).Domain := by
  letI := G.countable
  have h (x : (G.extension U).Domain) : ∃ t, Val_d G.M G.D U t x.val :=
    (G.val_range U x.val).mp x.property
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y e
    have k := hf x
    rw [e] at k
    exact Subtype.ext (val_unique_l k (hf y))
  exact hi.countable

theorem ReflectedGround.extension_transitive {x y : SG_set.{u+1}}
    (m : Ext_l G.names U y) (k : x ∈ y) : Ext_l G.names U x :=
  ext_transitive_l G.names U m k

theorem ReflectedGround.extension_wf : _root_.WellFounded (G.extension U).mem :=
  ext_wf_l G.names U

variable {U}

theorem ReflectedGround.satisfies_at (g : Generic_d G.M G.D G.R G.z U)
    {p : G.M.Domain} (hp : U p) {s : Sentence}
    (h : ∀ ρ, Forces_d G.M G.D G.R G.z s.formula ρ p) :
    (G.extension U).SatisfiesSentence s := by
  let Z := ZFC.models_zf_l G.zfc
  obtain ⟨t,ht⟩ := G.someName
  obtain ⟨x,hx,_⟩ := val_exists_unique_l G.M G.wellFounded (ground_setlike_l G.M) G.D U ht
  let y : (G.extension U).Domain := ⟨x,(G.val_range U x).mpr ⟨t,hx⟩⟩
  let ρ : Env G.M 0 := ⟨Fin.elim0,fun _ => t⟩
  let η : Env (G.extension U) 0 := ⟨Fin.elim0,fun _ => y⟩
  have values : Val_env_d (E := G.extension U) (fun s v => Val_d G.M G.D U s v.val) ρ η :=
    fun i => match i with | .bound j => Fin.elim0 j | .free _ => hx
  have sat := (val_formula_eval_l G.conditions (ZF.modelsKP Z) (ZF.separates_l Z) g
    G.wellFounded (ground_setlike_l G.M) G.someName s.formula s.freeClosed ρ η values).2.mp
      ⟨p,hp,h ρ⟩
  rw [Structure.satisfiesSentence_iff]
  exact fun _ => (Formula.closed_env_l _ s.freeClosed
    (show η.bound = Fin.elim0 from rfl)).mp sat

theorem ReflectedGround.satisfies (g : Generic_d G.M G.D G.R G.z U)
    {s : Sentence} (h : Boolean.sentence B s = ⊤) :
    (G.extension U).SatisfiesSentence s := by
  obtain ⟨p,hp⟩ := g.inhabited
  have hp' := g.proper p hp
  exact G.satisfies_at g hp (fun ρ => G.force_top h ρ p hp'.1 hp'.2)

theorem ReflectedGround.extension_zfc (g : Generic_d G.M G.D G.R G.z U) :
    (G.extension U).Models ZFC :=
  ⟨ext_extensional_l G.names U,fun s hs => G.satisfies g (Boolean.zfc_top B s hs)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
