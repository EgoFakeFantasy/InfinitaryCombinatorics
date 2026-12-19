import MorassKeepRecords

/-! # Recording a new placement

Keep only records from earlier stages before adding the new graph.
No restriction on unused entries in a presentation is required.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ clip_positions (Z : M.Models ZF) (S h : M.Domain) :
    ∃ U, ∀ i x k a, Located_d U i x k a ↔ M.mem i h ∧ Located_d S i x k a := by
  obtainₛ U,read := ⟪p ∈ S | ∃ i ∈ h, ∃ k H, Rd_triple_d(p,i,k,H)⟫
  refine ⟨U,?_⟩
  intro i x k a
  constructor
  · rintro ⟨H,⟨p,m,e⟩,d⟩
    obtain ⟨ps,_,ih,_,_,t⟩ := (read _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l e t
    exact ⟨ih,H,⟨p,ps,e⟩,d⟩
  rintro ⟨ih,H,⟨p,ps,e⟩,d⟩
  exact ⟨H,⟨p,(read _).mpr ⟨ps,i,ih,k,H,e⟩,e⟩,d⟩

theoremₛ record_at (Z : M.Models ZF) (S h j H : M.Domain) :
    ∃ T, (∀ i, M.mem i h → ∀ x k a, Located_d T i x k a ↔ Located_d S i x k a) ∧
      Positions_d T h j H ∧ ∀ i x k a, Located_d T i x k a → Until_d i h := by
  obtain ⟨U,old⟩ := clip_positions Z S h
  obtain ⟨p,e⟩ := triple_ex Z h j H
  obtainₛ T,add := ⟪U ∪ {p}⟫
  have read i x k a : Located_d T i x k a ↔
      Located_d U i x k a ∨ i = h ∧ k = j ∧ Rd_entry_d x a H := by
    constructor
    · rintro ⟨F,⟨t,m,d⟩,b⟩
      rcases (add _).mp m with tu|rfl
      · exact .inl ⟨F,⟨t,tu,d⟩,b⟩
      obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l d e
      exact .inr ⟨rfl,rfl,b⟩
    rintro (⟨F,⟨t,m,d⟩,b⟩|⟨rfl,rfl,b⟩)
    · exact ⟨F,⟨t,(add _).mpr (.inl m),d⟩,b⟩
    exact ⟨H,⟨p,(add _).mpr (.inr rfl),e⟩,b⟩
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z) h
  refine ⟨T,?_,?_,?_⟩
  · intro i ih x k a
    have ne : i ≠ h := fun e => irr (e ▸ ih)
    rw [read,old]
    simp only [ih,ne,true_and,false_and,or_false]
  · intro x k a
    rw [read,old]
    simp only [irr,false_and,false_or,true_and]
    rfl
  intro i x k a m
  rcases (read _ _ _ _).mp m with d|⟨rfl,_⟩
  · exact .inr ((old _ _ _ _).mp d).1
  exact .inl rfl

theoremₛ PlacedRow_d.record (put : PlacedRow_d G D E h S r j z H w)
    (p : M.SuccessorOf r h) (s : M.SuccessorOf j r)
    (hz : Rd_entry_d h z B) (zo : M.IsOrdinal z)
    (stage : Stage Z E n) (jn : M.mem j n)
    (same : ∀ i, M.mem i h → ∀ x k a, Located_d T i x k a ↔ Located_d S i x k a)
    (pos : Positions_d T h j H) : RowRecord_d G B E T h r j z H w := by
  obtain ⟨⟨_,c,rank,lift,stall⟩,site,rigid⟩ := put
  have id' : Copies E E n := fun _ _ _ _ => Iff.rfl
  have hn := stage.down (stage.down jn s.predecessor_mem) p.predecessor_mem
  exact ⟨p,s,hz,zo,pos,c,rank,Unchanged_d.lifts id' same jn lift,
    Unchanged_d.stall id' same (stage.ord.transitive _ hn) jn stall,site,rigid⟩

end InfinitaryCombinatorics.Jensen.Morass
