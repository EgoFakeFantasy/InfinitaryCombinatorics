import Formalizations.UniversalNull.PrefixExchange

/-! Choose one condition below a positive event before any matching.
Every simultaneous exchange inside its cells leaves that condition below
the translated event, for arbitrary internal finite tables. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (M : Structure.{u}) in
set_predicate Within_d / within_m (n H) in M :=
  ⟪∀ c d k i a l j b, entry_sat_l(c,d,H) → tile_sat_l(c,k,i,a) → tile_sat_l(d,l,j,b) →
    Formula.satisfies_extensionalEq_iff_eq(k,l) ∧ n ⊆ i ∧ n ⊆ j ∧ CantorMass.agree_sat_l(n,a,b)⟫

theoremₛ exchange_cell (inside : Within_d M n H) (xy : Exchange_d pairs w P H k x l y) :
    k = l ∧ CantorMass.Agree_d M n x y := by
  rcases xy with ⟨c,d,cd,i,a,j,b,ct,dt,t,_,tx,ty⟩ | ⟨_,rfl,rfl⟩
  · obtain ⟨eq,ni,nj,ab⟩ := inside c d k i a l j b cd ct dt
    exact ⟨eq,link (flip (trim ni tx.1)) (link ab (trim nj ty.1))⟩
  exact ⟨rfl,fun _ _ => Iff.rfl⟩

theoremₛ stable (sys : System_d pairs w P X T R b D V)
    (reg : Regular_d M D V A S z) (hq : M.mem q A) (ne : q ≠ z) :
    ∃ p, M.mem p q ∧ ∃ n, M.mem n w ∧ Level_d M w P b p n ∧
      ∀ f h, Induces_d pairs w P D V A S f h →
      (∀ k x l y, Point_d M f k x l y → k = l ∧ CantorMass.Agree_d M n x y) →
      ∀ U, ent q U h → M.mem p U := by
  obtain_dep ⟨p,pq⟩ := Insertion.nonempty_open Z reg ne
  have hp := (((reg.1 q).mp hq).1 p pq).1
  obtain_dep ⟨_,n,hn,level⟩ := (sys.2.1 p).mp hp
  refine ⟨p,pq,n,hn,level,?_⟩
  rintro f h ⟨g,aut,read,lift⟩ cell U qu
  have pp : ent p p g := by
    refine (read p p).mpr ⟨hp,hp,?_⟩
    intro k hk x hx l _ y hy xy a
    obtain ⟨rfl,eq⟩ := cell k x l y xy
    exact ⟨level.2 k hk x hx y hy eq a,level.2 k hk y hy x hx (flip eq) a⟩
  exact (read_motion Z aut lift qu pp).mpr pq

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Stabilizer_d / stabilizer_m () bound in M using K₀ :=
  ⟪∀ w P X T R b D V A S z F G r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → system_sat_l(w,P,X,T,R,b,D,V) →
    regular_sat_l(D,V,A,S,z) → family_sat_l(w,P,X,F) → acts_sat_l(w,P,D,V,A,S,F,G,r) →
    ∀ q ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) →
      ∃ p ∈ q, ∃ n ∈ w, level_sat_l(w,P,b,p,n) ∧
        ∀ N ∈ w, ∀ H, matching_sat_l(P,N,H) → within_sat_l(n,H) →
          ∃ f ∈ F, ∃ h ∈ G, entry_sat_l(f,h,r) ∧
            (∀ i j, entry_sat_l(i,j,f) → entry_sat_l(j,i,f)) ∧
            (∀ k x l y, point_sat_l(f,k,x,l,y) ↔ k ∈ w ∧ x ∈ P ∧ l ∈ w ∧ y ∈ P ∧
              exchange_sat_l(w,P,H,k,x,l,y)) ∧
            ∀ U, entry_sat_l(q,U,h) → p ∈ U⟫

theoremₛ stabilizer_in_model : Stabilizer_d pairs := by
  intro w P X T R b D V A S z F G r hw power sys reg fam act q hq ne
  obtain_dep ⟨p,pq,n,hn,level,law⟩ := stable Z sys reg hq ne
  refine ⟨p,pq,n,hn,level,?_⟩
  intro N hN H mat inside
  obtain_dep ⟨f,hf,sym,read⟩ := exchange_pieces Z hw power sys.1 hN mat fam
  obtain_dep ⟨h,hh,fh⟩ := act.1.2.2 f hf
  refine ⟨f,hf,h,hh,fh,sym,read,law f h ((act.2.2 f h).mp fh).2 ?_⟩
  intro k x l y xy
  exact exchange_cell Z inside ((read k x l y).mp xy).2.2.2.2

def stabilizer : Sentence := ⟨stabilizer_m,stabilizer_m_freeClosed⟩

theoremₛ derives_stabilizer : Derives ZFC stabilizer := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (stabilizer_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (stabilizer_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
