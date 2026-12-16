import InfinitaryCombinatorics.PCF.SmallCoupledCuts
import InfinitaryCombinatorics.PCF.ReaderReflection
import InfinitaryCombinatorics.PCF.TailWitnesses

/-!
# Readings indexed by a small alphabet over a possibly large family of inner laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

structure LabelQuotient (a : I → Cardinal.{u}) (K : Ideal X) (W : X → Ideal I)
    (π : X → Z) (b : Z → Cardinal.{u}) : Prop where
  regular : ∀ i, (a i).IsRegular
  prog : ∀ i, #I < a i
  width : ∀ i, #Z < a i
  labels : ∀ z, (b z).IsRegular
  size : ∀ z, #Z < b z
  ultra : ∀ x, (W x).IsUltrafilterDual
  reads : K.Eventually fun x => HasTrueCofinality (frame a (W x)) (length (b (π x)))

theorem LabelQuotient.extend (q : LabelQuotient a K W π b) (h : K.Le P) :
    LabelQuotient a P W π b :=
  { q with reads := h _ q.reads }

theorem LabelQuotient.proper (q : LabelQuotient a K W π b) (h : K.IsProper) :
    (K.fubini W).IsProper :=
  fun hs => h.not_eventually_of_forall_not (P := fun x => (W x).Small (fun _ => True))
    (fun x => (q.ultra x).1) hs

end InfinitaryCombinatorics.PCF
