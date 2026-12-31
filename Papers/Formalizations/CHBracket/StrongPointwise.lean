import Formalizations.CHBracket.MixedPresentations
import Formalizations.CHBracket.StrongDiagram
import Formalizations.CHBracket.MeasurableSource

/-!
# The full mixed forcing theorem as one sentence of ZFC

All the quantifiers over cardinals, presentations and conditions are
in the language of set theory. Each witness to the large cardinal
hypothesis is itself the ordinal that becomes the new second
uncountable cardinal.

Haoxuan Ye
-/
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
open Axiomatization Axiomatization.Inside

open Embeddings YesMetaZFC.SetTheory.LargeCardinal

variable (I : kpair_convention_l.Interpretation M) (H : BinarySchema 5) in
set_predicate AtLength_d / atLength_m (k) in M using I, H :=
  ⟪(∃ w X δ b F G D V, presentation_sat_l(k,w,X,δ,b,F,G,D,V)) ∧
    ∀ w X δ b F G D V, presentation_sat_l(k,w,X,δ,b,F,G,D,V) →
      outcome_sat_l(k,w,X,δ,b,F,G,D,V)⟫

variable (I : kpair_convention_l.Interpretation M) (H : BinarySchema 5) in
set_predicate Pointwise_d / pointwise_m () bound in M using I, H :=
  ⟪∀ k, (gitman_sat_l(k) ∨ strongAt_sat_l(k) ∨ measurable_sat_l(k)) → atLength_sat_l(k)⟫

def pointwise : Sentence := ⟨pointwise_m history,pointwise_m_freeClosed _⟩

theorem at_length (z : M.Models ZFC) (count : Enumerated M) {k : M.Domain}
    (s : StrongAt_d M k) : AtLength_d (pairing z) history k := by
  have r := (ready_iff z).mp (weaken z (rich z s))
  exact ⟨presentation_exists z r.2.1.2.1.1.1,fun _ _ _ _ _ _ _ _ =>
    every_presentation z count s⟩

theorem derive_pointwise : Derives ZFC pointwise := by
  apply derive_countable (.zf .extensionality)
  intro N z count
  rw [at_env _ N.nonempty.some]
  apply (pointwise_sat_l (pairing z) history z.1 _).mpr
  intro k h
  apply at_length z count
  rcases h with g|s|m
  · exact Embeddings.to_strong z g
  · exact s
  exact Measurables.to_strong z m

theorem pointwise_of_zfc (z : M.Models ZFC) : Pointwise_d (pairing z) history :=
  (pointwise_sat_l (pairing z) history z.1 _).mp
    ((at_env _ M.nonempty.some).mp (FirstOrderSemantics.sound_l z derive_pointwise))


/-- No countability restriction on the model when reading the forcing theorem. -/
theorem prescribed_extension (z : M.Models ZFC) {k w X δ b F G D V : M.Domain}
    (s : Gitman_d (pairing z) k)
    (it : Presentation_d (pairing z) history k w X δ b F G D V)
    {U} (g : Generic_d M D V D U) :
    let N := extension_l M (ZFC.models_zf_l z) D V D U
    ∃ t : N.Models ZFC, ∃ e : M.Domain → N.Domain,
      OverGround M N e ∧ Positions_d (pairing t) (e X) (e k) ∧ N.Models negative := by
  obtain ⟨rows,h,c⟩ := (pointwise_of_zfc z k (.inl s)).2 w X δ b F G D V it
  have st := rows.2.2.2.2.2.2.1
  obtain ⟨p,hp⟩ := g.inhabited
  have gb := g.upward p b hp st.base (st.top p (g.proper p hp).1)
  have u := ZFC.models_zf_l z
  obtain ⟨e,chk,full,inj,ords⟩ := check_map_ordinals_l st.order u g gb
  have t := preserves_zfc_l st.order z g
  exact ⟨t,e,⟨inj,full,ords,u,D,V,U,st.order,g,id,fun _ _ => Iff.rfl,Function.injective_id,
    Function.surjective_id,gval_check_map_l st.order u g gb e chk⟩,h.read z st.order g chk,
    counter_iff.mpr ⟨t,c.all_generics u g⟩⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
