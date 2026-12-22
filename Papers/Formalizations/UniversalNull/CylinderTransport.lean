import Formalizations.UniversalNull.PrefixDisjoint
import Formalizations.UniversalNull.UnaryAction

/-! A single element of the existing countable group takes any given
cylinder onto any other, even for overlapping cylinders. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

include Z in
theoremₛ above_two (hw : M.IsOmega w) (hk : M.mem k w) (hl : M.mem l w) :
    ∃ N, M.mem N w ∧ M.mem k N ∧ M.mem l N := by
  obtain_dep ⟨i,si,hi⟩ := hw.1.2 k hk
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 l hl
  obtain_dep ⟨N,hN,subI,subJ⟩ := join_nat Z hw hi hj
  exact ⟨N,hN,subI k si.predecessor_mem,subJ l sj.predecessor_mem⟩

include Z in
theoremₛ pair_exchange (kn : M.mem k N) (ln : M.mem l N) (in' : M.mem i N) (jn : M.mem j N)
    (ct : Tile_d M c k i a) (dt : Tile_d M d l j b) (ne : k ≠ l) (P : M.Domain) :
    ∃ H, Matching_d M P N H ∧ ent c d H ∧ ∀ x y, ent x y H → x = c ∨ x = d := by
  obtainₛ U,pair := ⟪{c,d}⟫
  obtainₛ H,_graph,read := ⟪x,y ∈ U | (x = c ∧ y = d) ∨ (x = d ∧ y = c)⟫ using pairs
  have hc := (pair c).mpr (.inl rfl)
  have hd := (pair d).mpr (.inr rfl)
  have cd := (read c d).mpr ⟨hc,hd,.inl ⟨rfl,rfl⟩⟩
  have dc := (read d c).mpr ⟨hd,hc,.inr ⟨rfl,rfl⟩⟩
  refine ⟨H,⟨?_,?_⟩,cd,fun x y xy => (pair x).mp ((read x y).mp xy).1⟩
  · intro x y xy
    rcases ((read x y).mp xy).2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨dc,k,kn,i,in',a,ct⟩
    exact ⟨cd,l,ln,j,jn,b,dt⟩
  intro x y u v r z _ xy uv hx hu
  rcases ((read x y).mp xy).2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ((read u v).mp uv).2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact (ne ((footprint ct hx).1.trans (footprint dt hu).1.symm)).elim
  · exact (ne ((footprint ct hu).1.trans (footprint dt hx).1.symm)).elim
  exact ⟨rfl,rfl⟩

include Z in
theoremₛ one_exchange (kn : M.mem k N) (ln : M.mem l N) (in' : M.mem i N) (jn : M.mem j N)
    (ct : Tile_d M c k i a) (dt : Tile_d M d l j b) (ne : k ≠ l) (P : M.Domain) :
    ∃ H, Matching_d M P N H ∧ ent c d H := by
  obtain_dep ⟨H,mat,cd,_⟩ := pair_exchange Z kn ln in' jn ct dt ne P
  exact ⟨H,mat,cd⟩

variable (hw : M.IsOmega w) (py : pow P w) (space : prod X w P)
    (fam : Family_d pairs w P X F)
include hw py space fam

theoremₛ symmetric_exchange (hk : M.mem k w) (hl : M.mem l w) (ne : k ≠ l)
    (hi : M.mem i w) (hj : M.mem j w) (a b : M.Domain) :
    ∃ f, M.mem f F ∧ (∀ r s, ent r s f → ent s r f) ∧ (∀ x y, M.mem x P → M.mem y P →
      Replaces_d pairs w P i a j b x y → Point_d M f k x l y) ∧
      ∀ u x, M.mem u w → M.mem x P → u ≠ l → (u = k → ¬ Agree_d M i a x) →
        Point_d M f u x u x := by
  obtain_dep ⟨K,hK,hkK,hlK⟩ := above_two Z hw hk hl
  obtain_dep ⟨I,hI,hiI,hjI⟩ := above_two Z hw hi hj
  obtain_dep ⟨N,hN,kn,un⟩ := join_nat Z hw hK hI
  obtain_dep ⟨r,ia⟩ := (pairs).total i a
  obtain_dep ⟨s,jb⟩ := (pairs).total j b
  obtain_dep ⟨c,kc⟩ := (pairs).total k r
  obtain_dep ⟨d,ld⟩ := (pairs).total l s
  have ct : Tile_d M c k i a := ⟨r,kc,ia⟩
  have dt : Tile_d M d l j b := ⟨s,ld,jb⟩
  obtain_dep ⟨H,mat,cd,only⟩ := pair_exchange Z (kn k hkK) (kn l hlK) (un i hiI) (un j hjI) ct dt ne P
  obtain_dep ⟨f,hf,sym,read⟩ := exchange_pieces Z hw py space hN mat fam
  refine ⟨f,hf,sym,fun x y hx hy xy => (read k x l y).mpr
    ⟨hk,hx,hl,hy,.inl ⟨c,d,cd,i,a,j,b,ct,dt,xy⟩⟩,?_⟩
  intro u x hu hx ul out
  refine (read u x u x).mpr ⟨hu,hx,hu,hx,.inr ⟨?_,rfl,rfl⟩⟩
  intro c' d' cd' here
  rcases only _ _ cd' with rfl|rfl
  · obtain ⟨eq,ag⟩ := footprint ct here
    exact out eq.symm ag
  exact ul (footprint dt here).1.symm

theoremₛ isolated_exchange (hk : M.mem k w) (hl : M.mem l w) (ne : k ≠ l)
    (hi : M.mem i w) (hj : M.mem j w) (a b : M.Domain) :
    ∃ f, M.mem f F ∧ (∀ x y, M.mem x P → M.mem y P →
      Replaces_d pairs w P i a j b x y → Point_d M f k x l y) ∧
      ∀ u x, M.mem u w → M.mem x P → u ≠ l → (u = k → ¬ Agree_d M i a x) →
        Point_d M f u x u x := by
  obtain_dep ⟨f,hf,_,send,idle⟩ := symmetric_exchange Z hw py space fam hk hl ne hi hj a b
  exact ⟨f,hf,send,idle⟩

theoremₛ across_keys (hk : M.mem k w) (hl : M.mem l w) (ne : k ≠ l)
    (hi : M.mem i w) (hj : M.mem j w) (a b : M.Domain) :
    ∃ f, M.mem f F ∧ ∀ x y, M.mem x P → M.mem y P →
      Replaces_d pairs w P i a j b x y → Point_d M f k x l y := by
  obtain_dep ⟨f,hf,send,_⟩ := isolated_exchange Z hw py space fam hk hl ne hi hj a b
  exact ⟨f,hf,send⟩

theoremₛ carry_cylinder (hk : M.mem k w) (hl : M.mem l w)
    (hi : M.mem i w) (hj : M.mem j w) (a b : M.Domain) :
    ∃ f, M.mem f F ∧ ∀ x y, M.mem x P → M.mem y P →
      Replaces_d pairs w P i a j b x y → Point_d M f k x l y := by
  obtain_dep ⟨u,hu,ku,lu⟩ := above_two Z hw hk hl
  have ne : k ≠ u := fun eq => KP.mem_irrefl_d kp u (eq ▸ ku)
  have ne' : u ≠ l := fun eq => KP.mem_irrefl_d kp u (eq.symm ▸ lu)
  obtain_dep ⟨f,hf,first⟩ := across_keys Z hw py space fam hk hu ne hi hi a a
  obtain_dep ⟨g,hg,second⟩ := across_keys Z hw py space fam hu hl ne' hi hj a b
  obtain_dep ⟨N,hN,fp⟩ := (fam f).mp hf
  obtain_dep ⟨O,hO,gp⟩ := (fam g).mp hg
  obtain_dep ⟨B,hB,h,hp,comp⟩ := compose_pieces Z hw py space hN hO fp gp
  refine ⟨h,(fam h).mpr ⟨B,hB,hp⟩,?_⟩
  rintro x y hx hy ⟨t,ht,tx,ty⟩
  exact (comp k x l y).mpr
    ⟨u,x,first x x hx hx ⟨t,ht,tx,tx⟩,second x y hx hy ⟨t,ht,tx,ty⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
