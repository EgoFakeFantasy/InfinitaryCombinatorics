import RandomProjectionName

/-! Recovering the selected trial and its realization name in the intermediate extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ Ω p)
local_alias "middle" => extension_l M zf C S C Ω

/-- Prefix transport fixes each checked parameter. -/
theoremₛ fixes_checks (row : Row_stage_d M α B R b)
    {ι : (prior).Domain → (middle).Domain} (pr : PrefixMap Z B R C S Ω ι)
    (a : M.Domain → (prior).Domain)
    (val : ∀ y c, Check_d M b y c → Qval_d M B R B (fun p => M.mem p B ∧ Ω p) c (a y))
    (e : M.Domain → (middle).Domain)
    (chk : ∀ y c, Check_d M b y c → Qval_d M C S C Ω c (e y)) : ∀ y, ι (a y) = e y := by
  intro y
  obtain_dep ⟨c,cy,_⟩ := zf_check_l M zf row.base y
  exact qval_unique_l (pr.names _ c (val y c cy)) (chk y c cy)

theoremₛ descend_check (row : Row_stage_d M α B R b)
    {ι : (prior).Domain → (middle).Domain} (pr : PrefixMap Z B R C S Ω ι)
    (a : M.Domain → (prior).Domain)
    (val : ∀ y c, Check_d M b y c → Qval_d M B R B (fun p => M.mem p B ∧ Ω p) c (a y))
    (e : M.Domain → (middle).Domain)
    (chk : ∀ y c, Check_d M b y c → Qval_d M C S C Ω c (e y))
    (name : Name_d M B τ) (vr : Qval_d M C S C Ω τ (e r)) :
    Qval_d M B R B (fun p => M.mem p B ∧ Ω p) τ (a r) := by
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ Ω p) name
  have eq := pr.injective ((qval_unique_l (pr.names x τ vx) vr).trans
    (fixes_checks Z row pr a val e chk r).symm)
  exact eq ▸ vx

/-- A successful entry read in the middle extension matches the
original trial at precisely the same index. Only the entries of
the two lists are checked, never the lists themselves. -/
theoremₛ matching (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (hm : M.mem m B)
    (name : Name_d M B τ)
    (valid : Valid Z w b B R D V Q N m τ θ)
    (tr : Transport Z w b J N β C S D V Q U i Y f)
    (mapF : Reindexed Z w b B R N f m θ ψ)
    (gen : Generic_d M C S C Ω) (gm : Ω m)
    (ez : (middle).Models ZFC) (e : M.Domain → (middle).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M C S C Ω c (e a))
    (vr : Qval_d M C S C Ω τ (e r))
    {X F : (middle).Domain} (vx : Qval_d M C S C Ω θ X) (vf : Qval_d M C S C Ω ψ F)
    (hn : M.mem n w) (winning : Trial M e F n c K j) :
    ∃ p H l T t d, Trial M e X n p H l ∧ M.mem p D ∧ ent p r V ∧ M.mem H Q ∧ M.mem l w ∧
      Decisions_d M w C S K ∧ M.mem j w ∧ M.SuccessorOf j l ∧ M.mem T Q ∧ M.mem T N ∧
      Insert_d M J l H U T ∧ M.mem t N ∧ Context_d M d w C D V T p j i Y ∧
      Pledge_d (M := M) aPlan (Definable.nilEnv b) b C S c d K t := by
  obtain_dep ⟨ι,pr⟩ := prefix_model Z row.order next.order first gen
  have pm : M.mem m B ∧ Ω m := ⟨hm,gm⟩
  have gb := pr.generic.upward m b pm row.base (row.top m hm)
  obtain_dep ⟨a,val,full,inj⟩ := check_map_l row.order zf pr.generic gb
  have eq := fixes_checks Z row pr a val e chk
  have v := descend_check Z row pr a val e chk name vr
  let P := fun p => M.mem p B ∧ Ω p
  obtain_dep ⟨F₀,v₀⟩ := name_value_l (R := R) (z := B) (U := P) valid.1
  obtain_dep ⟨F₁,v₁⟩ := name_value_l (R := R) (z := B) (U := P) mapF.1
  have ex := qval_unique_l (pr.names F₀ θ v₀) vx
  have ef := qval_unique_l (pr.names F₁ ψ v₁) vf
  subst X F
  obtain_dep ⟨_,⟨_,seq⟩,inputs⟩ := valid.2 P pr.generic pm pr.zfc a val r v _ v₀
  have move := (mapF.2 P pr.generic pm pr.zfc a val _ _ v₀ v₁).2
  obtain_dep ⟨p,H,l,hp,pn,pp,hq,hN,hl,trial⟩ := inputs n hn
  obtain_dep ⟨c',K',j',T,t,d,trial',_,_,_,_,dec,hj,succ,ht,tn,mix,nt,data,plan⟩ :=
    pass_trial Z pr.zfc a inj full hull wn tr hn seq.1 move trial hp.1 pn hq hN hl
  have up := trial_up pr.zfc ez a e ι pr.injective pr.full eq trial'
  obtain ⟨_,inj'⟩ := check_info Z next gen gb.2 e chk
  obtain_dep ⟨_,fn⟩ := move.1
  obtain ⟨rfl,rfl,rfl⟩ := trial_unique ez e inj'
    (image_function_l ι pr.injective pr.full fn).1 winning up
  exact ⟨p,H,l,T,t,d,trial_up pr.zfc ez a e ι pr.injective pr.full eq trial,hp.1,pp,hq,hl,
    dec,hj,succ,ht,tn,mix,nt,data,plan⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
