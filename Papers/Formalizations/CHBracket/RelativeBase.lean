import YesMetaZFC.SetTheory.Axioms.ZFCMinus
import YesMetaZFC.SetTheory.Ord.Code.Admissible
import Formalizations.CHBracket.FiniteBase
import Formalizations.CHBracket.InitialSet

/-!
# The inner source as a ZFC⁻ model in an arbitrary ambient model

The outer structure may be ill-founded. Codes and ordinals in the source
are always interpreted relative to its given membership relation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

theorem minus_iff (t : Sentence) : Minus t ↔ ZFCMinus t := by
  constructor <;> intro h <;> cases h <;> constructor

theorem minus_of_model (e : Extensional S) (m : Model_d S U) (p : ∃ x, S.mem x U) :
    (part S U p).Models ZFCMinus := by
  have a := models_minus e m p
  exact ⟨a.1,fun t k => a.2 _ ((minus_iff t).mpr k)⟩

theorem ordinal (k : S.Models KP) {a} (h : Ord_d S a) : S.IsOrdinal a := by
  obtain ⟨o,_,e⟩ := KP.ordinal_part_l k h.1
  obtain ⟨d,r⟩ := KP.difference_exists_d k o a
  refine KP.ordinal_of_transitive_l k h.1 ?_
  intro x m
  by_contra n
  have b : S.mem x d := (r x).mpr ⟨m,fun j => n ((e _).mp j).2⟩
  obtain ⟨y,u,v⟩ := KP.mem_minimal_exists_d k ⟨_,b⟩
  obtain ⟨c,l⟩ := (r y).mp u
  refine l ((e y).mpr ⟨c,KP.ordinal_of_transitive_l k (h.2 y c) ?_⟩)
  intro z t
  have s := h.1 y c z t
  by_contra f
  exact v z ((r z).mpr ⟨s,fun j => f ((e _).mp j).2⟩) t

theorem link {f x y : S.Domain} : Link_d S f x y ↔ Rd_entry_d x y f :=
  ⟨fun ⟨p,t,h⟩ => ⟨p,h,t⟩,fun ⟨p,h,t⟩ => ⟨p,t,h⟩⟩

theorem size_of_equinumerous (k : S.Models KP) {a b}
    (h : S.Equinumerous (kp_pair_l k) a b) : SameSize_d S a b := by
  obtain ⟨f,⟨w,i⟩,s⟩ := h
  refine ⟨f,?_,?_⟩
  · intro x m
    obtain ⟨y,t,u⟩ := w.2.2 _ m
    exact ⟨_,t,link.mpr u,fun _ _ r => w.1.2 _ _ _ u (link.mp r)⟩
  intro y m
  obtain ⟨x,t,u⟩ := s _ m
  exact ⟨_,t,link.mpr u,fun _ _ r => i _ _ _ u (link.mp r)⟩

theorem cardinal (k : S.Models KP) (h : Start_d S κ) : S.IsCardinal (kp_pair_l k) κ :=
  ⟨ordinal k h.1,fun a m t => h.2.1 a m (size_of_equinumerous k t)⟩

theorem uncountable (z : S.Models ZF) (h : Start_d S κ) {w} (hw : S.IsOmega w) :
    S.mem w κ := by
  obtain ⟨a,m,⟨b,q,_⟩,l⟩ := h.2.2
  have k := ZF.modelsKP z
  have o := ordinal k h.1
  have j := o.mem m
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) j with rfl|t|t
  · exact m
  · exact o.transitive _ m _ t
  obtain ⟨n,_,s⟩ := hw.exists_predecessor_of_mem_of_nonempty z t ⟨b,q⟩
  obtain ⟨c,u,v⟩ := l n s.predecessor_mem
  apply False.elim
  apply KP.mem_irrefl_d k n
  rcases (s c).mp u with f|f
  · exact (j.mem s.predecessor_mem).transitive _ f _ v
  exact z.1.eq_of_same_members _ _ f ▸ v

theorem infinite (z : S.Models ZF) (h : Start_d S κ) {w} (hw : S.IsOmega w) :
    S.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP z)) w κ :=
  ⟨cardinal _ h,ZF.exists_inclusionInjection z _ (h.1.1 _ (uncountable z h hw))⟩

theorem limit (z : S.Models ZF) (h : Start_d S κ) : S.IsLimitOrdinal κ := by
  obtain ⟨_,hw⟩ := ZF.exists_omega z
  exact ZF.infiniteCardinal_isLimitOrdinal z _ hw (ZF.omega_cardinal_l _ z hw) (infinite z h hw)

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
