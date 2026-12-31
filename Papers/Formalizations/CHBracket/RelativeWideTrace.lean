import Formalizations.CHBracket.RelativeDouble
import Formalizations.CHBracket.RelativeTails

/-!
# Weak amenability for a square of tests

Compress the row labels using the same ordinal pairing in the source
and the ground. Selection on the compressed rows is an instance
of ordinary weak amenability. Pull its answer back to the square.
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

namespace Frame
variable (W : Frame (S := S) κ)

theorem square_labels : ∃ F, S.mem F W.U ∧ Fn0_d W.box κ F ∧
    ∀ p q d, Rd_entry_d p d F → Rd_entry_d q d F → p = q := by
  obtain ⟨Y,F,_,h,s⟩ := W.square.choose_spec
  have f := h.2.2.2.1
  refine ⟨_,F.property,f.mono_target_l s,fun p q d u v => ?_⟩
  have b := (f.bound_l u).1
  have c := (f.bound_l v).1
  obtain ⟨i,_,j,_,e⟩ := h.2.1.1 p b
  obtain ⟨x,_,y,_,r⟩ := h.2.1.1 q c
  have z := ((h.codes_l W.zf i j d).mpr ⟨_,b,e,u⟩).1
  have t := ((h.codes_l W.zf x y d).mpr ⟨_,c,r,v⟩).1
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l (kp_pair_l W.kp) W.zf z t
  exact kpair_unique_l S W.zfc.1 e r

theorem wide_trace {R} (r : S.mem R W.U) :
    ∃ C, S.mem C W.U ∧ ∀ p, S.mem p C ↔
      S.mem p W.box ∧ W.single.Big (fun i => Rd_entry_d p i R) := by
  obtain ⟨F,m,u,v⟩ := W.square_labels
  let T : W.X.Domain := ⟨_,r⟩
  let f : W.X.Domain := ⟨_,m⟩
  let X := W.double.carrier
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ G, h := ⟪a ∈ D | ∃ j i, kpair0_sat_l(a,j,i) ∧
    ∃ p, Rd_entry_d(p,j,f) ∧ Rd_entry_d(p,i,T)⟫ via sep
  have t : Table W.K W.K G (fun j i => ∃ p, Rd_entry_d p j f ∧ Rd_entry_d p i T) :=
    cut_table K d h
  have read (p j) (e : Rd_entry_d p j F) :
      W.single.Big (fun i => Rd_entry_d j i G.val) ↔ W.single.Big (fun i => Rd_entry_d p i R) := by
    obtain ⟨a,b⟩ := u.bound_l e
    let x : W.X.Domain := ⟨_,W.down W.box_mem a⟩
    refine W.single.congr fun i n => (W.rectangle t b n).trans ?_
    constructor
    · rintro ⟨y,g,k⟩
      have q := v _ _ _ ((W.entry_iff _ _ _).mp g) e
      exact q ▸ (W.entry_iff _ _ _).mp k
    exact fun l => ⟨x,(W.entry_iff _ _ _).mpr e,(W.entry_iff _ _ _).mpr l⟩
  obtain ⟨B,l,w⟩ := W.trace G.property
  let A : W.X.Domain := ⟨_,l⟩
  obtainₛ C, c := ⟪p ∈ X | ∃ j ∈ A, Rd_entry_d(p,j,f)⟫ via sep
  refine ⟨_,C.property,fun p => ?_⟩
  constructor
  · intro n
    let x : W.X.Domain := ⟨_,W.down C.property n⟩
    obtain ⟨a,j,k,g⟩ := (c x).mp n
    exact ⟨a,(read _ _ ((W.entry_iff _ _ _).mp g)).mp ((w _).mp k).2⟩
  rintro ⟨a,b⟩
  obtain ⟨j,n,g⟩ := u.2.1 _ a
  let x : W.X.Domain := ⟨_,W.down W.box_mem a⟩
  let y : W.X.Domain := ⟨_,W.small n⟩
  exact (c x).mpr ⟨a,y,(w j).mpr ⟨n,(read p j g).mpr b⟩,(W.entry_iff _ _ _).mpr g⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
