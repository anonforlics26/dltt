{-# OPTIONS --safe #-}
module W where

open import Base
open import Sum

private
  variable
    ℓ ℓ' : Level



Finᵒ : ℕ → ltyp ℓ
Finᵒ zero = ⊥ᵒ
Finᵒ (suc n) = ⊤ᵒ ⊕ Finᵒ n

Finfree : (n : ℕ) → (k : Finᵒ {ℓ = ℓ} n ．) → ◇ ⊩ k ∶ Finᵒ n
Finfree (suc n) (inl snd₁) = unitl' _
Finfree (suc n) (inr k) = unitl' _ ∘ Finfree n k


-- TODO only in terms of Fin?

module _
  {A : ltyp ℓ} {m : ℕ} {(B , bs) : A ⇒ finltyp}
  {a : A ．}
  {f : B a ． → Wᵒ A m (B , bs) ．}
  {Δ₀ : sply ℓ}
  {Δ₁ : B a ． → sply ℓ}
  where
  introWᵒ :
    Δ₀ ⊩ a ∶ A
    → ((y : B a ．) → Δ₁ y ⊩ f y ∶ Wᵒ A m (B , bs))
    → Δ₀ ^ m ⨾ ⨂ (B a) (bs a) Δ₁ ⊩ sup a f ∶ Wᵒ A m (B , bs)
  introWᵒ δ₀ δ₁ = ⊩^ m δ₀ ⨾ᶠ ⨂ᶠ δ₁

-- TODO exchange Δ₀ and Δ₁ below



-- module TEST
--   {A : ltyp ℓ} {m : ℕ} {(B , bs) : A ⇒ finltyp}
--   {C : Wᵒ A m (B , bs) ⇒ ltyp}
--   {c : (a : A ．) → (f : B a ． → Wᵒ A m (B , bs) ．) → ((y : B a ．) → C (f y) ．) → C (sup a f) ．}
--   {Δ₁ : A ． → sply ℓ}
--   {Δ₂ :  {z : Wᵒ A m (B , bs) ．} → C z ． → sply ℓ}
--   where
--   elimWᵒ' :
--      ({x : A ．} {f : B x ． → Wᵒ A m (B , bs) ．} {g : (y : B x ．) → C (f y) ．} →
--       (x ∶ A) ^ m ⨾ Δ₁ x ⨾ ⨂ (B x) (bs x) (λ y → Δ₂ (g y)) ⊩ c x f g ∶ C (sup x f))
--       → ({x : A ．} {f : B x ． → Wᵒ A m (B , bs) ．}{g : (y : B x ．) →  C (f y) ．}  {y : B x ．}
--         → Δ₂ (g y) ⊩ g y ∶ C (f y))
--     → (w : Wᵒ A m (B , bs) ．)
--     → w ∶ Wᵒ A m (B , bs) ⨾ recW (λ a Δ' → Δ₁ a ⨾ ⨂ (B a) (bs a) Δ') w ⊩ elimW c w ∶ C w
--   elimWᵒ' δ δ' = elimW (λ x f g → δ {x} ∘ ((id ((x ∶ A) ^ m) ⨾ᶠ (id (Δ₁ x) ⨾ᶠ (⨂ᶠ (λ x' → {!δ' {x = x} {f} {g}!}) ∘ ⨂lax) ∘ assoc' _ _ _ ∘ swap _ _ ⨾ᶠ id _ ∘ assoc _ _ _) ∘ assoc' _ _ _) ))

module _
  {A : ltyp ℓ} {m : ℕ} {(B , bs) : A ⇒ finltyp}
  {C : Wᵒ A m (B , bs) ⇒ ltyp}
  {c : (a : A ．) → (f : B a ． → Wᵒ A m (B , bs) ．) → ((y : B a ．) → C (f y) ．) → C (sup a f) ．}
  {Δ₁ : A ． → sply ℓ}
  where
  elimWᵒ' :
    ({x : A ．} {f : B x ． → Wᵒ A m (B , bs) ．} {g : (y : B x ．) → C (f y) ．} →
      (x ∶ A) ^ m ⨾ Δ₁ x ⨾ ⨂ (B x) (bs x) (λ y → g y ∶ C (f y)) ⊩ c x f g ∶ C (sup x f))
    → (w : Wᵒ A m (B , bs) ．)
    → w ∶ Wᵒ A m (B , bs) ⨾ recW (λ a Δ' → Δ₁ a ⨾ ⨂ (B a) (bs a) Δ') w ⊩ elimW c w ∶ C w
  elimWᵒ' δ = elimW (λ x f g → δ {x} ∘
    (id ((x ∶ A) ^ m) ⨾ᶠ (id (Δ₁ x) ⨾ᶠ (⨂ᶠ g ∘ ⨂lax)
      ∘ assoc' _ _ _ ∘ swap _ _ ⨾ᶠ id _ ∘ assoc _ _ _) ∘ assoc' _ _ _))

  elimWᵒ :
    {Δ₀ : sply ℓ} {p : Wᵒ A m (B , bs) ．} →
    ({x : A ．} {f : B x ． → Wᵒ A m (B , bs) ．} {g : (y : B x ．) → C (f y) ．} →
      (x ∶ A) ^ m ⨾ Δ₁ x ⨾ ⨂ (B x) (bs x) (λ y → g y ∶ C (f y)) ⊩ c x f g ∶ C (sup x f))
      → (Δ₀ ⊩ p ∶ Wᵒ A m (B , bs))
    → Δ₀ ⨾ recW (λ a Δ' → Δ₁ a ⨾ ⨂ (B a) (bs a) Δ') p ⊩ elimW c p ∶ C p
  elimWᵒ {p = p} δ δ₁ = elimWᵒ' δ p ∘ δ₁ ⨾ᶠ id _

module _
  {A : ltyp ℓ} {m : ℕ} {(B , bs) : A ⇒ finltyp}
  {C : Wᵒ A m (B , bs) ⇒ ltyp}
  {c : (a : A ．) → (f : B a ． → Wᵒ A m (B , bs) ．) → ((y : B a ．) → C (f y) ．) → C (sup a f) ．}
  {Δ₁ : A ． → sply ℓ}
  where
  compWᵒ :
    ({x : A ．} {f : B x ． → Wᵒ A m (B , bs) ．} {g : (y : B x ．) → C (f y) ．} →
      (x ∶ A) ^ m ⨾ Δ₁ x ⨾ ⨂ (B x) (bs x) (λ y → g y ∶ C (f y)) ⊩ c x f g ∶ C (sup x f))

      → {a : A ．}
      → {f : B a ． → Wᵒ A m (B , bs) ．}
      -- → {g : (y : B a ．) → C (f y) ．}
      → {Δ₀ : sply ℓ}
      → (Δ₀ ⊩ a ∶ A)
      -- → ((y : B a ． ) → recW (λ x Δ → Δ₁ x ⨾ ⨂ (B x) (bs x) Δ ) (f y) ⊩ elimW {P = λ y → C y ．} c (f y) ∶ C (f y))
      -- → (⨂ (B a) (bs a) (λ y → recW (λ x Δ → Δ₁ x ⨾ ⨂ (B x) (bs x) Δ ) (f y)) ⊩ ⨂ (B a) (bs a) (λ y → elimW {P = λ y → C y ．} c (f y) ∶ C (f y)))
      → Δ₀ ^ m ⨾ Δ₁ a ⨾ ⨂ (B a) (bs a) (λ y → elimW {P = λ y → C y ．} c (f y) ∶ C (f y)) ⊩
        c a f (λ y → elimW {P = λ z → C z ．} c (f y))
        -- elimW {P = λ z → C z ．} c (sup a f)
          ∶ C (sup a f)
  compWᵒ δ {a} {f} δ₀ = δ {g = (λ y → elimW {P = λ y → C y ．} c (f y))} ∘ ⊩^ m δ₀ ⨾ᶠ id _
  -- δ {g = g} ∘ ⊩^ m δ₀ ⨾ᶠ id (Δ₁ a) ⨾ᶠ ⨂ᶠ λ x → δ₁ {x}



module _
  {A : ltyp ℓ} {m : ℕ} {(B , bs) : A ⇒ finltyp}
  {C : ltyp ℓ}
  {c : (a : A ．) → (B a ． → C ．) → C ．}
  {Δ₁ : A ． → sply ℓ}
  where
  recWᵒ' :
    ({x : A ．} {g : B x ．  → C ．} →
      (x ∶ A) ^ m ⨾ Δ₁ x ⨾ ⨂ (B x) (bs x) (λ y → g y ∶ C) ⊩ c x g ∶ C)
    → (w : Wᵒ A m (B , bs) ．)
    → w ∶ Wᵒ A m (B , bs) ⨾ recW (λ a Δ' → Δ₁ a ⨾ ⨂ (B a) (bs a) Δ') w ⊩ recW c w ∶ C
  recWᵒ' δ = elimWᵒ' {A = A} {m} {(B , bs)} {λ _ → C} δ

  recWᵒ :
    {Δ₀ : sply ℓ} {p : Wᵒ A m (B , bs) ．} →
    ({x : A ．} {g : B x ．  → C ．} →
    (x ∶ A) ^ m ⨾ Δ₁ x ⨾ ⨂ (B x) (bs x) (λ y → g y ∶ C) ⊩ c x g ∶ C)
    → (Δ₀ ⊩ p ∶ Wᵒ A m (B , bs))
    → Δ₀ ⨾ recW (λ a Δ' → Δ₁ a ⨾ ⨂ (B a) (bs a) Δ') p ⊩ recW c p ∶ C
  recWᵒ {p = p} δ = elimWᵒ {A = A} {m} {(B , bs)} {λ _ → C} {p = p} δ


-- module _
-- {A : ltyp ℓ} {m : ℕ} {B : A ⇒ ltyp}
-- {Δ : A ． → Supply ℓ}
-- {C : ltyp ℓ}
-- {c : (a : A ．) → (B a ． → C ．) → C ．}
-- where
-- recWsply :
-- ({a : A ．} {g : B a ． → C ．} → (a ∶ A) ^ m ⨾ Δ a ⨾ ∪ (B a) (λ y → g y ∶ C) ⊩ c a g ∶ C)
-- → (w : W' A m B ．)
-- → w ∶ W' A m B ⨾ recW (λ a Δ' → Δ a ⨾ ∪ (B a) Δ') w ⊩ recW c w ∶ C
-- recWsply δ = elimW (λ a f g → δ {a} {λ b → recW c (f b)} ∘
-- (id ((a ∶ A) ^ m) ⨾ᶠ (id (Δ a) ⨾ᶠ (∪ᶠ g ∘ ∪lax) ∘ assoc' _ _ _ ∘ swap _ _ ⨾ᶠ id _ ∘ assoc _ _ _) ∘ assoc' _ _ _))

-- TODO computation rule!



