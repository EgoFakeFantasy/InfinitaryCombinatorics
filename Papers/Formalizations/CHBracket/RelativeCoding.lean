import Formalizations.CHBracket.RelativeSquare
import Formalizations.CHBracket.RelativeMeet

/-!
# Passing an arbitrary binary relation to a source

The coded relation in the source is recovered literally, without a
change of coordinates. This argument also works if the ambient order
on the ordinals is externally ill-founded.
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

theorem Frame.decode (W : Frame (S := S) κ) {R A}
    (r : GridSubset (S := S) κ R) (a : S.mem A W.U)
    (v : ∀ p i j c, S.mem i κ → S.mem j κ → KPair_d S p i j →
      Oc_pair_d (kp_pair_l W.kp) i j c → (S.mem p R ↔ S.mem c A)) : S.mem R W.U := by
  obtain ⟨X,Y,F,c,t,_⟩ := W.square
  let u : W.X.Domain := ⟨_,a⟩
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtainₛ B, b := ⟪p ∈ X | ∃ y ∈ u, Rd_entry_d(p,y,F)⟫ via sep
  have reads (p : W.X.Domain) (m : W.X.mem p X) : S.mem p.val R ↔ W.X.mem p B := by
    obtain ⟨i,hi,j,hj,e⟩ := t.2.1.1 _ m
    obtain ⟨d,_,q⟩ := c.2.2.2.1.2.1 _ m
    have e' := (W.entry_iff _ _ _).mp q
    have f := ((t.codes_l W.zf i j d.val).mpr ⟨_,m,e,e'⟩).1
    rw [v _ _ _ _ hi hj e f,b p]
    refine ⟨fun p => ⟨m,d,p,q⟩,?_⟩
    rintro ⟨_,y,n,l⟩
    have eq := (fn0_function_l K c.2.2.2.1).1.2 _ _ _ l q
    exact (show W.X.mem d u from eq ▸ n)
  have eq : R = B.val := by
    apply W.zfc.1.eq_of_same_members
    intro p
    constructor
    · intro m
      have e := (grid_iff W.kp t.2.1 _).mpr (r _ m)
      exact (reads ⟨_,W.down X.property e⟩ e).mp m
    intro m
    let x : W.X.Domain := ⟨_,W.down B.property m⟩
    exact (reads x ((b x).mp m).1).mpr m
  exact eq.symm ▸ B.property

theorem relation_source (z : S.Models ZFC) (h : StrongAt_d S κ) {R}
    (r : GridSubset (S := S) κ R) : ∃ W : Source (S := S) κ, S.mem R W.U := by
  obtain ⟨A,k,v⟩ := grid_code (ZFC.models_zf_l z) h.1 R
  obtain ⟨W,a⟩ := choose_source z h k
  exact ⟨W,W.decode r a v⟩


namespace Frame
variable (W : Frame (S := S) κ)

theorem column {R i} (r : S.mem R W.U) (m : S.mem i κ) :
    ∃ A, S.mem A W.U ∧ ∀ x, S.mem x A ↔ S.mem x κ ∧ Rd_entry_d x i R := by
  let a : W.X.Domain := ⟨_,W.small m⟩
  let f : W.X.Domain := ⟨_,r⟩
  let k := W.K
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtainₛ B, b := ⟪x ∈ k | Rd_entry_d(x,a,f)⟫ via sep
  refine ⟨_,B.property,fun x => ?_⟩
  constructor
  · intro t
    let u : W.X.Domain := ⟨_,W.down B.property t⟩
    exact ⟨((b u).mp t).1,(W.entry_iff _ _ _).mp ((b u).mp t).2⟩
  rintro ⟨t,q⟩
  let u : W.X.Domain := ⟨_,W.small t⟩
  exact (b u).mpr ⟨t,(W.entry_iff u a f).mpr q⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
